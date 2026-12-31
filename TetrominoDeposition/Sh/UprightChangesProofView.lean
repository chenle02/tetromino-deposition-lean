/-
Le Chen. T:sh-order, I14 W1. The ordinary paths of one original in the coordinates of its
cut. The class maximum is the greatest total, and a path near it which passes the cut meets
the witness of its class shortly before the cut. Adapted from Sh/SquareMatch/OneRadius
(Translate, Board, Transfer, Witness). Book, Chapter 20, E:sh-match-2.
-/
module

public import TetrominoDeposition.Sh.UprightChangesProofPair
public import TetrominoDeposition.Sh.UprightRefillProofTranslate
public import TetrominoDeposition.Sh.UprightWindowsProofBest

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set
open scoped Classical NNReal

namespace TetrominoDeposition.Sh.Upright.Matching.Paired

open Shells Shells.CuttingPlanarity
open Anchor (pre)
open Graphical (Counts)
open Cell (AxisZ)
open Exchange (Cut SameLaunches moveLayer moveLayer_before moveLayer_le movePath_across
  of_moved)
open Exchange.Moments (carry carry_site carry_on carry_of_on time_move)
open Shells.Interior (shiftPath shiftAxis shift_launch shift_across shift_undo)
open Shells.Variables (Scales)
open Refill (system age band)
open Refill.Box (listOf ticket_iff time_le)

universe u

variable {X : AxisZ} {d : Cuts.Data} {m : Counts} {o : Cut} {p g : History} {J : Bool}
  {S : Scales} {v r L τ R h D₀ ξ ξ' w x y : ℝ}

/-- The time from the cut to the end. -/
def rem (d : Cuts.Data) (o : Cut) : ℝ := d.H - o.1

/-- The path in coordinates about the cut. -/
def shown (d : Cuts.Data) (o : Cut) (p : History) : History := carry (rem d o) o.2 p

lemma shown_pay : pay (shown d o p) = pay p := Refill.Films.reward

lemma move_first (d : Cuts.Data) (o : Cut) :
    moveLayer (rem d o) (pre d.H) = before (-o.1) := by
  rw [pre,moveLayer_before]
  congr 1
  unfold rem
  ring

lemma move_last (d : Cuts.Data) (o : Cut) :
    moveLayer (rem d o) (pre 0) = before (rem d o) := by
  rw [pre,moveLayer_before]
  simp

lemma same (hX : Sees X (system d m o)) (hs : Windows.Admissible (system d m o)) :
    SameLaunches (rem d o) (pre d.H) (pre 0) (shiftAxis o.2 (Anchor.axis m)) X := by
  intro t i e h₁ h₂
  have h₃ : -(d.H:ℝ) ≤ t := time_le h₁
  have h₄ : t < 0 := by
    rw [show pre 0 = before 0 by simp [pre]] at h₂
    rcases (time_le h₂ : t ≤ 0).lt_or_eq with h|rfl
    · exact h
    · exact absurd (pre_lt_post 0) h₂.not_gt
  have h₅ : -o.1 ≤ t + rem d o := by unfold rem; linarith
  have h₆ : t + rem d o < rem d o := by linarith
  have hl := hs.reads (t+rem d o) i e h₅ h₆
  have he : t + rem d o - (system d m o).rest = t := by
    change t + (d.H - o.1) - (d.H - o.1) = t
    ring
  rw [he] at hl
  refine (hX _ _ h₅ h₆).trans (hl.trans ?_)
  rw [shift_launch]
  simp only [Launch,ite_eq_right (not_lt.mpr h₄.le),Bar.edgeAxis,Anchor.axis]
  rfl

lemma inward (hX : Sees X (system d m o)) (hs : Windows.Admissible (system d m o))
    (hp : path m (pre d.H) (pre 0) p) :
    (shown d o p).Across X none (before (-o.1)) (before (rem d o)) := by
  have hq := movePath_across ((shift_across o.2).mpr hp) (same hX hs)
  rw [move_first,move_last] at hq
  exact hq

lemma outward (hX : Sees X (system d m o)) (hs : Windows.Admissible (system d m o))
    (hp : p.Across X none (before (-o.1)) (before (rem d o))) :
    ∃ g, path m (pre d.H) (pre 0) g ∧ p = shown d o g := by
  rw [← move_first,← move_last] at hp
  obtain ⟨f,hf,he⟩ := of_moved (same hX hs) hp
  have hb : shiftPath o.2 (shiftPath (-o.2) f) = f := by simpa using shift_undo f (-o.2)
  refine ⟨shiftPath (-o.2) f,(shift_across o.2).mp ?_,?_⟩
  · rwa [hb]
  · rw [shown,carry,hb,he]

lemma shown_start : (shown d o p).start = p.start - o.2 := rfl

/-- One start of the class J with its own offer, seen from the cut. -/
def Opens (d : Cuts.Data) (o : Cut) (J : Bool) (i : ℤ) (x : ℝ) : Prop :=
  ∃ k, i = (listOf d J).site k - o.2 ∧ x = (listOf d J).offer k

lemma offers_eq (d : Cuts.Data) (J : Bool) :
    d.offers J = Free (listOf d J).site (listOf d J).offer := by cases J <;> rfl

lemma scored_iff : scored (d.offers J) p x ↔
    ∃ c, Opens d o J (shown d o p).start c ∧ x = c + pay p := by
  rw [offers_eq,ticket_iff]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨_,⟨k,by rw [shown_start,hk],rfl⟩,rfl⟩
  · rintro ⟨_,⟨k,hk,rfl⟩,rfl⟩
    rw [shown_start,sub_left_inj] at hk
    exact ⟨k,hk,rfl⟩

lemma runs_iff : (system d m o).Runs (some (none,false)) J p x ↔
    p.Across (system d m o).axis none (before (-o.1)) (before (rem d o)) ∧
      Opens d o J p.start x := by
  rw [Exchange.Windows.runs_iff]
  refine and_congr Exchange.Windows.idle_iff ?_
  cases J with
  | true =>
    change (∃ k, d.list.site k = p.start + o.2 ∧ _) ↔ ∃ k, p.start = d.list.site k - o.2 ∧ _
    exact exists_congr fun k => and_congr_left fun _ =>
      ⟨fun h => by rw [h]; ring,fun h => by rw [h]; ring⟩
  | false =>
    change (p.start + o.2 = d.list.j ∧ x = 0) ↔ ∃ _ : Fin 1, p.start = d.list.j - o.2 ∧ x = 0
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨0,by rw [← h₁]; ring,h₂⟩
    · rintro ⟨_,h₁,h₂⟩
      exact ⟨by rw [h₁]; ring,h₂⟩

lemma self_sees (s : Exchange.System) : Sees s.axis s := fun _ _ _ _ => Iff.rfl

/-- The class maximum of the data at the cut is the greatest total. -/
lemma greatest (paths : UprightPaths.{u}) (hs : Windows.Admissible (system d m o))
    (J : Bool) : IsGreatest (totals m (pre d.H) (pre 0) (d.offers J))
      (Windows.best (system d m o) J) := by
  constructor
  · obtain ⟨p,c,hp,he⟩ := Windows.idle_attained paths hs J
    obtain ⟨hp,hc⟩ := runs_iff.mp hp
    obtain ⟨g,hg,rfl⟩ := outward (self_sees _) hs hp
    exact ⟨g,hg,scored_iff.mpr ⟨c,hc,by rw [he,shown_pay]⟩⟩
  · rintro x ⟨g,hg,hx⟩
    obtain ⟨c,hc,rfl⟩ := scored_iff (o := o).mp hx
    have h := Windows.idle_le paths hs (runs_iff.mpr ⟨inward (self_sees _) hs hg,hc⟩)
    rwa [shown_pay] at h

lemma seen_le (paths : UprightPaths.{u}) (hX : Sees X (system d m o))
    (hs : Windows.Admissible (system d m o))
    (hp : p.Across X none (before (-o.1)) (before (rem d o))) (ho : Opens d o J p.start x) :
    x + pay p ≤ Windows.best (system d m o) J := by
  obtain ⟨g,hg,rfl⟩ := outward hX hs hp
  rw [shown_pay]
  exact (greatest paths hs J).2 ⟨g,hg,scored_iff.mpr ⟨x,ho,rfl⟩⟩

/-- A path near the class maximum competes in the sense of the long path test. -/
lemma competes (paths : UprightPaths.{u}) (hX : Sees X (system d m o))
    (hs : Windows.Admissible (system d m o))
    (hp : p.Across X none (before (-o.1)) (before (rem d o))) (ho : Opens d o J p.start x)
    {b : ℝ} (hb : Windows.best (system d m o) J - b ≤ x + pay p) :
    Swaps.Competes X none (Free (fun k => (listOf d J).site k - o.2) (listOf d J).offer) b p := by
  have hor (t : ℝ) : Variables.ordinary (before t) = before t := by
    refine ite_eq_right fun h => ?_
    have : (0:Fin 3) = 1 := congrArg (fun c : Layer => (ofLex c).2) h
    exact absurd this (by decide)
  have hsc (q : History) (a : ℝ) :
      scored (Free (fun k => (listOf d J).site k - o.2) (listOf d J).offer) q a ↔
        ∃ c, Opens d o J q.start c ∧ a = c + pay q := by
    have h := ticket_iff (A := ⟨(listOf d J).size,(listOf d J).nonempty,
      fun k => (listOf d J).site k - o.2,(listOf d J).offer,0⟩) (p := q) (h := a)
    refine h.trans ⟨?_,?_⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨_,⟨k,hk,rfl⟩,rfl⟩
    · rintro ⟨_,⟨k,hk,rfl⟩,rfl⟩
      exact ⟨k,hk,rfl⟩
  refine ⟨hp.1,_,_,?_,(hsc _ _).mpr ⟨x,ho,rfl⟩,hb⟩
  rw [hp.2.1,hp.2.2,hor,hor]
  constructor
  · obtain ⟨g,hg,hx⟩ := (greatest paths hs J).1
    obtain ⟨c,hc,he⟩ := scored_iff (o := o).mp hx
    exact ⟨_,inward hX hs hg,(hsc _ _).mpr ⟨c,hc,by rw [he,shown_pay]⟩⟩
  · rintro a ⟨q,hq,ha⟩
    obtain ⟨c,hc,rfl⟩ := (hsc _ _).mp ha
    exact seen_le paths hX hs hq hc

/-- A path near the class maximum which passes the cut within one width
is controlled on the box of radius 8r. -/
lemma controlled (paths : UprightPaths.{u}) (hX : Sees X (system d m o))
    (hR : Ready S r L τ R d m o) (hr : 0 < r) (hW : 1 ≤ S.W r) {C δ η : ℝ}
    (hl : Swaps.LongPaths X none v r (S.W r) (S.B r) 8 1 C δ η R)
    (hp : p.Across X none (before (-o.1)) (before (rem d o))) (ho : Opens d o J p.start x)
    (hb : Windows.best (system d m o) J - S.B r ≤ x + pay p)
    (hc : |(p.site (before 0) : ℝ)| ≤ 1) :
    Swaps.Controlled p none v (8*r) (C*S.W r) (C*S.B r) (δ*r) (η*S.W r) := by
  obtain ⟨h₁,h₂,h₃⟩ := hR.room
  have hd : p.duration = d.H := by
    rw [History.duration,hp.2.1,hp.2.2]
    change rem d o - -o.1 = _
    unfold rem
    ring
  refine hl _ _ _ (fun k => ?_) p (by rw [hd]; linarith) (by rw [hd]; exact h₃) ?_ ?_
    (competes paths hX hR.admissible hp ho hb) ⟨before 0,?_,?_,?_⟩
  · unfold Variables.nearSite
    rw [Int.cast_sub]
    cases J
    · exact hR.sites.2
    · exact hR.sites.1 k
  · rw [hp.2.1]
    change -o.1 ≤ 0
    linarith
  · rw [hp.2.2]
    change 0 ≤ rem d o
    unfold rem
    linarith
  · refine ⟨pre_layer _ _,?_,?_⟩
    · rw [hp.2.1]
      exact Pair.before_le (by linarith)
    · rw [hp.2.2]
      exact Pair.before_le (by unfold rem; linarith)
  · change |(0:ℝ)| ≤ _
    rw [abs_zero]
    positivity
  · unfold Variables.nearSite
    linarith

/-- Control about the cut confines the path in its own coordinates, also
at the layer above the end. -/
lemma confined (hr : 0 < r) (h₁ : 8*r ≤ o.1) (h₂ : o.1 + 8*r ≤ d.H)
    (hg : path m (pre d.H) (pre 0) g) {C c e f : ℝ}
    (hc : Swaps.Controlled (shown d o g) none v (8*r) C c e f) :
    Refill.confined d g o.1 (8*r) o.2 C := by
  have hin (a : Layer) (ha : IsLayer none a) (h : |time a + rem d o| ≤ 8*r)
      (hle : a ≤ pre 0) : |(g.site a : ℝ) - o.2| ≤ C := by
    have ht := abs_le.mp h
    have hon : g.On none a := by
      refine ⟨ha,?_,?_⟩
      · rw [hg.2.1]
        have hb : before (time a) ≤ a := (Refill.Box.faces ha).1
        refine le_trans (Pair.before_le ?_) hb
        unfold rem at ht
        linarith
      · rwa [hg.2.2]
    have hs := hc.1 _ (carry_on (s := rem d o) (d := o.2) hon)
      (by unfold Variables.nearTime; rwa [time_move])
    unfold Variables.nearSite at hs
    rwa [shown,carry_site,Int.cast_sub] at hs
  rintro a ⟨ha,hd⟩
  have hd' : |time a + rem d o| ≤ 8*r := by
    unfold age at hd
    unfold rem
    rwa [← add_sub_assoc]
  rcases le_or_gt a (pre 0) with hle|hlt
  · exact hin a ha hd' hle
  rw [← site_quiet hg.1.2.2.2.1 hlt.le fun e he hae =>
    absurd ((step_bounds hg.1 he).2.trans_eq hg.2.2) hae.not_ge]
  refine hin _ (pre_layer _ _) ?_ le_rfl
  have h0 : time (pre 0) = 0 := by simp [time,pre,Shells.before]
  have h3 := time_le hlt.le
  have h4 := (abs_le.mp hd').2
  rw [h0] at h3 ⊢
  unfold rem at h4 ⊢
  rw [abs_le]
  constructor <;> linarith

lemma eligible (paths : UprightPaths.{u}) (hs : Windows.Admissible (system d m o))
    (hr : 0 < r) (h₁ : 8*r ≤ o.1) (h₂ : o.1 + 8*r ≤ d.H)
    (hg : path m (pre d.H) (pre 0) g) (ho : Opens d o J (shown d o g).start x) {b C C' c e f : ℝ}
    (hb : Windows.best (system d m o) J - b ≤ x + pay g) (hC : C ≤ C')
    (hc : Swaps.Controlled (shown d o g) none v (8*r) C c e f) :
    d.near m J b g ∧ Refill.confined d g o.1 (8*r) o.2 C' :=
  ⟨⟨hg,_,_,scored_iff.mpr ⟨x,ho,rfl⟩,greatest paths hs J,by linarith⟩,
    fun a ha => (confined hr h₁ h₂ hg hc a ha).trans hC⟩

/-- The site about the cut at the scaled time of `face`. -/
lemma shown_site (d : Cuts.Data) (o : Cut) (p : History) (u : ℝ) :
    (shown d o p).site (before (u*r)) = p.site (face r d o u) - o.2 := by
  have h : before (u*r) = moveLayer (rem d o) (face r d o u) := by
    rw [face,moveLayer_before]
    congr 1
    unfold rem
    ring
  rw [h,shown,carry_site]

lemma shown_cost (d : Cuts.Data) (o : Cut) (p : History) (a b : Layer) :
    cost v ((shown d o p).restrict (moveLayer (rem d o) a) (moveLayer (rem d o) b)) =
      cost v (p.restrict a b) := Refill.Films.subprice

lemma cut_layer (hs : Windows.Admissible (system d m o)) :
    pre (d.atCut m o).r = face r d o 0 := by
  have h : 0 < (d.H : ℝ) - o.1 := sub_pos.mpr hs.time.2
  change before (-((((d.H : ℝ) - o.1).toNNReal : ℝ≥0) : ℝ)) = before (o.1 + 0*r - d.H)
  rw [Real.coe_toNNReal _ h.le]
  congr 1
  ring

/-- The two witnesses of one original, seen from its cut. -/
theorem pair (paths : UprightPaths.{u}) (hreg : RegularAxis X)
    (hX : Sees X (system d m o)) (hR : Ready S r L τ R d m o) (hr : 0 < r)
    (hW : 1 ≤ S.W r) (hB : 0 < S.B r) {C δ η : ℝ} (hCD : C ≤ D₀)
    (hl : Swaps.LongPaths X none v r (S.W r) (S.B r) 8 1 C δ η R)
    (hτ : τ ≤ ξ) (hξ : ξ ≤ 1) {q : Bool → History} {a : Bool → ℝ}
    (hw : Witnesses d m o L q a) (ht : Refill.Tests S d m o r D₀ ξ ξ' w) :
    Pair X v r (S.W r) (S.B r) C τ ξ (before (-o.1)) (before (rem d o)) (Opens d o)
      (Windows.best (system d m o)) (fun J => shown d o (q J)) a := by
  obtain ⟨h₁,h₂,-⟩ := hR.room
  have hs := hR.admissible
  have hq : ∀ J, path m (pre d.H) (pre 0) (q J) := by
    intro J
    cases J
    · exact hw.1.2.1.1.1
    · exact hw.1.1.1.1
  have hoff : ∀ J, Opens d o J (shown d o (q J)).start (a J) := by
    intro J
    obtain ⟨c,hc,he⟩ := scored_iff (o := o).mp
      (show scored (d.offers J) (q J) (a J + pay (q J)) from ⟨_,(hw.2 J).1,rfl⟩)
    rwa [add_right_cancel he]
  have hsl : ∀ J, Windows.best (system d m o) J ≤ a J + pay (q J) + τ*S.B r := by
    intro J
    linarith [(hw.2 J).2,hR.slack.1,hR.slack.2]
  have hτB : τ*S.B r ≤ ξ*S.B r := mul_le_mul_of_nonneg_right hτ hB.le
  have hξB : ξ*S.B r ≤ S.B r := mul_le_of_le_one_left hB.le hξ
  have hsite : ∀ J, (shown d o (q J)).site (before 0) = if J then 0 else 1 := by
    intro J
    have h := shown_site (r := r) d o (q J) 0
    rw [zero_mul,← cut_layer hs] at h
    rw [h]
    cases J
    · rw [hw.1.2.1.2.1]
      simp [Witness.Datum.site,Cuts.Data.atCut]
    · rw [hw.1.1.2.1]
      simp [Witness.Datum.site,Cuts.Data.atCut]
  have hone : ∀ J, |((shown d o (q J)).site (before 0) : ℝ)| ≤ 1 := by
    intro J
    rw [hsite]
    cases J <;> simp
  have hcon : ∀ J, Swaps.Controlled (shown d o (q J)) none v (8*r) (C*S.W r) (C*S.B r)
      (δ*r) (η*S.W r) := by
    intro J
    refine controlled paths hX hR hr hW hl (inward hX hs (hq J)) (hoff J) ?_ (hone J)
    rw [shown_pay]
    linarith [hsl J]
  have hrem : 8*r ≤ rem d o := by unfold rem; linarith
  have hon : ∀ J x, |x| ≤ 8*r → (shown d o (q J)).On none (before x) := by
    intro J x hx
    obtain ⟨h₃,h₄⟩ := abs_le.mp hx
    have hp := inward hX hs (hq J)
    exact ⟨pre_layer _ _,hp.2.1.trans_le (Pair.before_le (by linarith)),
      (Pair.before_le (h₄.trans hrem)).trans_eq hp.2.2.symm⟩
  have hcut : face r d o 0 = pre (d.atCut m o).r := (cut_layer hs).symm
  have hmove : moveLayer (rem d o) (pre (d.atCut m o).r) = before 0 := by
    rw [cut_layer (r := r) hs,face,moveLayer_before]
    congr 1
    unfold rem
    ring
  have hapart : ∀ c ≤ before 0,
      ¬ (shown d o (q true)).MeetsAt (shown d o (q false)) none c := by
    rintro c hc ⟨hp,hp',he⟩
    obtain ⟨b,hb,rfl⟩ := carry_of_on hp
    obtain ⟨b',hb',hbb⟩ := carry_of_on hp'
    obtain rfl := Exchange.moveLayer_inj.mp hbb
    rw [← hmove,moveLayer_le] at hc
    have hi : b' ∈ Icc (pre d.H) (pre (d.atCut m o).r) :=
      ⟨(hq true).2.1.symm.trans_le hb.2.1,hc⟩
    refine hw.1.2.2 b' ⟨⟨hb.1,hi⟩,⟨hb.1,hi⟩,?_⟩
    rw [site_piece (hq true).1.2.2.2.1 hi,site_piece (hq false).1.2.2.2.1 hi]
    rwa [shown,shown,carry_site,carry_site,sub_left_inj] at he
  refine ⟨hreg,hr,zero_lt_one.trans_le hW,hB,fun J => inward hX hs (hq J),hoff,
    fun J p x hp ho => seen_le paths hX hs hp ho,
    fun J => by rw [shown_pay]; exact hsl J,
    ⟨Pair.before_le (by linarith),Pair.before_le hrem⟩,⟨hsite true,hsite false⟩,
    ?_,fun J x hx => (hcon J).1 _ (hon J x hx) hx,
    fun J x y hx hy hxy => ((hcon J).2 _ _ (hon J x hx) (hon J y hy) (Pair.before_le hxy)
      hx hy).1,?_⟩
  · intro i J hiJ c hc hm
    cases i <;> cases J
    · exact hiJ rfl
    · exact hapart c hc hm
    · exact hapart c hc ⟨hm.2.1,hm.1,hm.2.2.symm⟩
    · exact hiJ rfl
  intro i J p x hp ho hb hc
  have hcp := controlled paths hX hR hr hW hl hp ho (by linarith) (by rw [hc]; exact hone i)
  obtain ⟨g,hg,rfl⟩ := outward hX hs hp
  have hCW : C*S.W r ≤ D₀*S.W r := mul_le_mul_of_nonneg_right hCD (zero_le_one.trans hW)
  rw [shown_pay] at hb
  obtain ⟨c,⟨hc₁,hc₂,hc₃⟩,hc₄,hc₅⟩ := (ht J).1 g (q J)
    (eligible paths hs hr h₁ h₂ hg ho hb hCW hcp)
    (eligible paths hs hr h₁ h₂ (hq J) (hoff J) (by linarith [hsl J]) hCW (hcon J))
    (o.1 - r/8) (by linarith) (by linarith)
  refine ⟨moveLayer (rem d o) c,⟨carry_on hc₁,carry_on hc₂,?_⟩,?_⟩
  · rw [shown,shown,carry_site,carry_site,hc₃]
  · rw [time_move]
    unfold age at hc₄ hc₅
    unfold rem
    constructor <;> linarith

end TetrominoDeposition.Sh.Upright.Matching.Paired

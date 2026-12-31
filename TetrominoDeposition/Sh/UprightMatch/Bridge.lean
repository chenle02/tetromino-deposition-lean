/-
Le Chen. T:sh-order, I14b, I14c. The tests and the witnesses of the statements read ages
and sites of the clocks. Here they are read about the cut, on any axis which shows the same
clocks between the two ends.
-/
module

public import Mathlib.Data.List.TakeWhile
public import TetrominoDeposition.Sh.UprightMatch.Reaxis
public import TetrominoDeposition.Sh.UprightMatch.Range
public import TetrominoDeposition.Sh.UprightMatch.Rebuilt
public import TetrominoDeposition.Sh.UprightRefillProofTranslate
public import TetrominoDeposition.Sh.UprightPositiveCutsProofPrices
public import TetrominoDeposition.Exchange.MatchAllowed

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Graphical (Counts)
open Cell (AxisZ Tag)
open Shells Shells.Variables Exchange Exchange.Match
open Shells.Lines (Datum)
open Anchor (pre post)
open Exchange.Windows (place place_site place_start place_finish place_undo)

universe u

/-- After its last layer a path keeps its last site. -/
lemma site_late {X : AxisZ} {o : ZeroOption} {p : History} {c : Layer} (hp : p.Valid X o)
    (h : p.last ≤ c) : p.site c = p.site p.last := by
  have e (c : Layer) (h : p.last ≤ c) :
      p.steps.takeWhile (fun d => decide (d.post ≤ c)) = p.steps :=
    List.takeWhile_eq_self_iff.mpr fun d hd => decide_eq_true ((hp.2.2.2.2.1 d hd).2.1.trans h)
  unfold History.site
  rw [e c h,e _ le_rfl]

variable {d : Cuts.Data} {m : Counts} {o : Cut} {S : Scales} {v r L τ R : ℝ}

local notation "Sys" => Refill.system

/-- The path p of the clocks, about the cut. -/
abbrev about (d : Cuts.Data) (o : Cut) (p : History) : History :=
  place ((d.H:ℝ)-o.1) o.2 p

lemma about_layer (x : ℝ) :
    moveLayer ((d.H:ℝ)-o.1) (before (o.1+x-d.H)) = before x := by
  rw [moveLayer_before]; congr 1; ring

lemma about_first : moveLayer ((d.H:ℝ)-o.1) (pre d.H) = before (-o.1) := by
  rw [pre,moveLayer_before]; congr 1; ring

lemma about_last : moveLayer ((d.H:ℝ)-o.1) (pre 0) = before ((d.H:ℝ)-o.1) := by
  rw [pre,moveLayer_before]; congr 1; simp

lemma ends_first : before (-o.1-((d.H:ℝ)-o.1)) = pre d.H := by
  rw [pre]; congr 1; ring

lemma ends_last : before (((d.H:ℝ)-o.1)-((d.H:ℝ)-o.1)) = pre 0 := by
  rw [pre]; congr 1; simp

lemma offers_group {J : Bool} {a b : ℤ} {c : ℝ} : d.offers J a b c ↔
    ∃ k, (Refill.First.group d J).site k = a ∧ c = (Refill.First.group d J).offer k := by
  have e : d.offers J = Free (Refill.First.group d J).site (Refill.First.group d J).offer := by
    cases J <;> rfl
  rw [e]
  constructor
  · rintro ⟨s,t,⟨k,hs,ho⟩,ht,hv⟩
    have : (0:ℝ) = t := WithBot.coe_injective ht
    exact ⟨k,hs,by rw [hv,← this,add_zero,ho]⟩
  · rintro ⟨k,hs,hc⟩
    exact ⟨_,0,⟨k,hs,rfl⟩,rfl,by rw [hc,add_zero]⟩

/-- The clocks of the past, placed about the cut. -/
lemma about_placed (hs : Windows.Admissible (Sys d m o)) :
    Exchange.Windows.Placed ((d.H:ℝ)-o.1) o.2 (pre d.H) (pre 0) (Anchor.axis m)
      (Sys d m o).axis := by
  have h : Exchange.Windows.Placed ((d.H:ℝ)-o.1) o.2 (before (-o.1-((d.H:ℝ)-o.1)))
      (before (((d.H:ℝ)-o.1)-((d.H:ℝ)-o.1))) (Anchor.axis m) (Sys d m o).axis :=
    Windows.placed hs (le_refl (-o.1)) (le_refl ((d.H:ℝ)-o.1))
  rwa [ends_first,ends_last] at h

/-- Ordinary paths of the clocks and ordinary runs of the system are the same. -/
lemma about_run (hs : Windows.Admissible (Sys d m o)) {J : Bool} {p : History} {c : ℝ}
    (hp : Anchor.path m (pre d.H) (pre 0) p) (hc : d.offers J p.start p.finish c) :
    (Sys d m o).Runs none J (about d o p) c := by
  have h := Exchange.Windows.place_across hp (r := (d.H:ℝ)-o.1) (d := o.2)
    (Y := (Sys d m o).axis) (about_placed hs)
  rw [about_first,about_last] at h
  refine Refill.First.runs.mpr ⟨h,Refill.First.ticket.mpr ?_⟩
  rw [place_start,sub_add_cancel]
  exact offers_group.mp hc

lemma about_back (hs : Windows.Admissible (Sys d m o)) {J : Bool} {q : History} {c : ℝ}
    (hq : (Sys d m o).Runs none J q c) :
    ∃ p, Anchor.path m (pre d.H) (pre 0) p ∧ d.offers J p.start p.finish c ∧
      about d o p = q := by
  obtain ⟨h,hc⟩ := Refill.First.runs.mp hq
  have hP := (about_placed hs).symm
  rw [about_first,about_last] at hP
  have h1 := Exchange.Windows.place_across h hP
  have e1 : moveLayer (-((d.H:ℝ)-o.1)) (before (-o.1)) = pre d.H := by
    rw [moveLayer_before,← sub_eq_add_neg,ends_first]
  have e2 : moveLayer (-((d.H:ℝ)-o.1)) (before ((d.H:ℝ)-o.1)) = pre 0 := by
    rw [moveLayer_before,← sub_eq_add_neg,ends_last]
  have h2 : (place (-((d.H:ℝ)-o.1)) (-o.2) q).Across (Anchor.axis m) none (pre d.H) (pre 0) := by
    rw [← e1,← e2]; exact h1
  refine ⟨_,h2,?_,?_⟩
  · refine offers_group.mpr ?_
    rw [place_start,sub_neg_eq_add]
    exact Refill.First.ticket.mp hc
  · have := place_undo (r := -((d.H:ℝ)-o.1)) (d := -o.2) (p := q)
    rwa [neg_neg,neg_neg] at this

/-- The greatest total of the class is the best value of the system. -/
lemma about_top (hs : Able (Sys d m o)) (J : Bool) :
    IsGreatest (totals m (pre d.H) (pre 0) (d.offers J)) (Windows.best (Sys d m o) J) := by
  constructor
  · obtain ⟨q,c,hq,e⟩ := (hs.top J).1
    obtain ⟨p,hp,hc,rfl⟩ := about_back hs.toAdmissible hq
    exact ⟨p,hp,c,hc,by rw [e,Windows.place_pay]⟩
  · rintro x ⟨p,hp,c,hc,rfl⟩
    refine (hs.top J).2 ⟨_,c,about_run hs.toAdmissible hp hc,?_⟩
    rw [Windows.place_pay]

lemma about_near (hs : Able (Sys d m o)) {J : Bool} {p : History} {c b : ℝ}
    (hq : (Sys d m o).Runs none J (about d o p) c)
    (hb : Windows.best (Sys d m o) J - b ≤ c + pay (about d o p)) : d.near m J b p := by
  obtain ⟨p',hp,hc,e⟩ := about_back hs.toAdmissible hq
  have e' : p' = p := by
    have := congrArg (place (-((d.H:ℝ)-o.1)) (-o.2)) e
    rwa [place_undo,place_undo] at this
  subst e'
  rw [Windows.place_pay] at hb
  exact ⟨hp,_,_,⟨c,hc,rfl⟩,about_top hs J,by linarith⟩

lemma about_site (p : History) (x : ℝ) :
    (about d o p).site (before x) = p.site (before (o.1+x-d.H)) - o.2 := by
  rw [← about_layer (d := d) (o := o) x,place_site]

/-- The meeting tests of R4, with any smaller range D₀'. -/
theorem about_meets (hs : Able (Sys d m o)) (hr : 0 < r) (hW : 0 ≤ S.W r)
    (room : 8*r ≤ o.1 ∧ o.1+8*r ≤ d.H) {D₀ D₀' ξ ξ' w : ℝ} (hD : D₀' ≤ D₀)
    (h : Refill.Tests S d m o r D₀ ξ ξ' w) :
    MeetsMany (Sys d m o) r (S.W r) (S.B r) D₀' ξ ξ' w := by
  have hDW := mul_le_mul_of_nonneg_right hD hW
  have key {J : Bool} {b : ℝ} {q : History}
      (hq : Tame (Sys d m o) J b (8*r) (D₀'*S.W r) q) :
      ∃ p, about d o p = q ∧ d.near m J b p ∧ Refill.confined d p o.1 (8*r) o.2 (D₀*S.W r) := by
    obtain ⟨c,hc,hb,hn⟩ := hq
    obtain ⟨p,hp,-,rfl⟩ := about_back hs.toAdmissible hc
    refine ⟨p,rfl,about_near hs hc hb,fun a ha => ?_⟩
    obtain ⟨la,ta⟩ := ha
    obtain ⟨t1,t2⟩ := abs_le.mp ta
    unfold Refill.age at t1 t2
    have hv := hp.1
    -- the layer a, or the last layer when a is the later face of the last time
    obtain ⟨a',ha',ta',ea⟩ : ∃ a', p.On none a' ∧ |time a'+d.H-o.1| ≤ 8*r ∧
        p.site a = p.site a' := by
      have f1 : p.first ≤ a := by
        rw [hp.2.1]
        refine Prod.Lex.le_iff.mpr ((show -(d.H:ℝ) ≤ time a by linarith).lt_or_eq.imp id ?_)
        exact fun e => ⟨e,Fin.zero_le _⟩
      rcases le_total a p.last with g | g
      · exact ⟨a,⟨la,f1,g⟩,ta,rfl⟩
      · refine ⟨p.last,on_last hv,?_,site_late hv g⟩
        have g1 : time p.last ≤ time a := Prod.Lex.monotone_fst _ _ g
        have g2 : time p.last = 0 := by rw [hp.2.2]; simp [time,pre,before]
        rw [abs_le]
        constructor <;> linarith
    have on' : (about d o p).On none (moveLayer ((d.H:ℝ)-o.1) a') :=
      ⟨moveLayer_isLayer ha'.1,moveLayer_le.mpr ha'.2.1,moveLayer_le.mpr ha'.2.2⟩
    have := hn _ on' (by
      change |time a'+((d.H:ℝ)-o.1)| ≤ 8*r
      rwa [← add_sub_assoc])
    rw [place_site,Int.cast_sub] at this
    rw [ea]
    exact this.trans hDW
  intro J p' q'
  obtain ⟨h1,h2⟩ := h J
  constructor
  · intro hp hq x z hx hz hxz
    obtain ⟨p,rfl,np,cp⟩ := key hp
    obtain ⟨q,rfl,nq,cq⟩ := key hq
    obtain ⟨c,⟨c1,c2,c3⟩,hc⟩ := h1 p q ⟨np,cp⟩ ⟨nq,cq⟩ (o.1+x) (by linarith) (by linarith)
    refine ⟨moveLayer ((d.H:ℝ)-o.1) c,?_,
      ⟨moveLayer_isLayer c1.1,moveLayer_le.mpr c1.2.1,moveLayer_le.mpr c1.2.2⟩,
      ⟨moveLayer_isLayer c2.1,moveLayer_le.mpr c2.2.1,moveLayer_le.mpr c2.2.2⟩,?_⟩
    · obtain ⟨g1,g2⟩ := hc
      unfold Refill.age at g1 g2
      change time c+((d.H:ℝ)-o.1) ∈ Ioo x z
      exact ⟨by linarith,by linarith⟩
    · rw [place_site,place_site,c3]
  · intro hp hq a ha _ ht
    obtain ⟨p,rfl,np,cp⟩ := key hp
    obtain ⟨q,rfl,nq,cq⟩ := key hq
    obtain ⟨c,rfl⟩ : ∃ c, moveLayer ((d.H:ℝ)-o.1) c = a := ⟨_,moveLayer_neg'⟩
    have hl : IsLayer none c := by
      have := moveLayer_isLayer (s := -((d.H:ℝ)-o.1)) ha.1
      rwa [moveLayer_neg] at this
    have := h2 p q ⟨np,cp⟩ ⟨nq,cq⟩ c ⟨hl,by
      have : time c+((d.H:ℝ)-o.1) = 0 := ht
      unfold Refill.age
      rw [show time c+d.H-o.1 = 0 by linarith,abs_zero]⟩
    rw [place_site,place_site,Int.cast_sub,Int.cast_sub,sub_sub_sub_cancel_right]
    refine this.trans (le_of_eq ?_)
    ring

/-- What the hypotheses on one original give, on the axis X. -/
theorem original (paths : UprightPaths.{u}) (hr : 0 < r) (hW : 0 ≤ S.W r) {X : AxisZ}
    (hX : Matching.Sees X (Sys d m o)) (h : Matching.Ready S r L τ R d m o)
    {D₀ D₀' ξ ξ' w : ℝ} (hD : D₀' ≤ D₀) (ht : Refill.Tests S d m o r D₀ ξ ξ' w) :
    Original S r D₀' ξ ξ' w τ R (onAxis (Sys d m o) X) := by
  have hX : Alike (Sys d m o) X (Sys d m o).axis := hX
  have hA := able paths h.admissible
  refine ⟨able paths (onAxis_admissible hX h.admissible),
    ⟨h.room.1,?_,h.room.2.2⟩,h.sites,?_,?_⟩
  · change 8*r ≤ (d.H:ℝ)-o.1
    linarith [h.room.2.1]
  · intro opt ho J p c hc
    exact (h.options opt ho J p c ((onAxis_runs hX).mp hc)).1
  · have tame {J b T K q} (h : Tame (onAxis (Sys d m o) X) J b T K q) :
        Tame (Sys d m o) J b T K q := by
      obtain ⟨c,h1,h2⟩ := h
      exact ⟨c,(onAxis_runs hX).mp h1,h2⟩
    intro J p q
    have := about_meets hA hr hW ⟨h.room.1,h.room.2.1⟩ hD ht J p q
    exact ⟨fun a b => this.1 (tame a) (tame b),fun a b => this.2 (tame a) (tame b)⟩

/-- The given witnesses, about the cut. -/
theorem witnesses (paths : UprightPaths.{u}) (hr : 0 < r) (hW : 1 ≤ S.W r) (hB : 0 ≤ S.B r)
    {X : AxisZ} (hX : Matching.Sees X (Sys d m o)) (h : Matching.Ready S r L τ R d m o)
    (hτ : τ ≤ 1) {p : Bool → History} {a : Bool → ℝ} (hw : Matching.Witnesses d m o L p a)
    {K Λ δ η : ℝ} (hK : Λ ≤ K)
    (hP : Swaps.LongPaths X none v r (S.W r) (S.B r) 8 1 Λ δ η R) :
    Witnesses (onAxis (Sys d m o) X) r (S.W r) (S.B r) K τ (fun J => about d o (p J)) a := by
  have hX : Alike (Sys d m o) X (Sys d m o).axis := hX
  have hA := able paths h.admissible
  have hA' := able paths (onAxis_admissible hX h.admissible)
  obtain ⟨⟨t1,t0,hap⟩,ho⟩ := hw
  have thr (J : Bool) : (d.atCut m o).Through J L (p J) := by cases J <;> [exact t0; exact t1]
  have hrest : ((d.atCut m o).r:ℝ) = (d.H:ℝ)-o.1 :=
    Real.coe_toNNReal _ (show 0 ≤ (d.H:ℝ)-o.1 by linarith [h.room.2.1])
  have er : pre (d.atCut m o).r = before (o.1+0-d.H) := by
    rw [pre,hrest]; congr 1; ring
  have runs (J) : (onAxis (Sys d m o) X).Runs none J (about d o (p J)) (a J) :=
    (onAxis_runs hX).mpr (about_run h.admissible (thr J).1.1 (ho J).1)
  have slack (J) : Windows.best (onAxis (Sys d m o) X) J - τ*S.B r ≤
      a J + pay (about d o (p J)) := by
    rw [Windows.place_pay]
    have := (ho J).2
    change Windows.best (Sys d m o) J - _ ≤ _
    linarith [h.slack.1,h.slack.2]
  have site (J) : (about d o (p J)).site (before 0) = if J then 0 else 1 := by
    rw [about_site,← er,(thr J).2.1]
    cases J
    · exact add_sub_cancel_left o.2 1
    · exact sub_self o.2
  have cut (J) : |((about d o (p J)).site (before 0):ℝ)| ≤ 1 := by
    rw [site J]; cases J <;> simp
  -- the two prefixes have no common layer before the cut
  have apart {c : Layer} (hc : time c < 0) :
      ¬ (about d o (p true)).MeetsAt (about d o (p false)) none c := by
    rintro ⟨o1,o2,he⟩
    obtain ⟨b,rfl⟩ : ∃ b, moveLayer ((d.H:ℝ)-o.1) b = c := ⟨_,moveLayer_neg'⟩
    have hl : IsLayer none b := by
      have := moveLayer_isLayer (s := -((d.H:ℝ)-o.1)) o1.1
      rwa [moveLayer_neg] at this
    rw [place_site,place_site,sub_left_inj] at he
    have on (J) (oJ : (about d o (p J)).On none (moveLayer ((d.H:ℝ)-o.1) b)) :
        (p J).On none b := ⟨hl,moveLayer_le.mp oJ.2.1,moveLayer_le.mp oJ.2.2⟩
    have b1 : pre d.H ≤ b := by
      have := (on true o1).2.1
      rwa [(thr true).1.1.2.1] at this
    have hc : time b+((d.H:ℝ)-o.1) < 0 := hc
    have b2 : b ≤ pre (d.atCut m o).r :=
      Prod.Lex.le_iff.mpr (.inl (show time b < -((d.atCut m o).r:ℝ) by rw [hrest]; linarith))
    have st (J) : ((p J).restrict (pre d.H) (pre (d.atCut m o).r)).site b = (p J).site b := by
      have hv := (thr J).1.1
      have h1 := on_first hv.1
      rw [hv.2.1] at h1
      refine cut_site (CuttingPlanarity.cutting _) hv.1 h1 ⟨before_layer _ _,?_,?_⟩ ⟨b1,b2⟩
      · rw [hv.2.1]; exact b1.trans b2
      · rw [hv.2.2]
        exact Interior.cyl_before (show -((d.atCut m o).r:ℝ) ≤ -((0:Graphical.Time):ℝ) by simp)
    exact hap b ⟨⟨hl,b1,b2⟩,⟨hl,b1,b2⟩,by rw [st,st,he]⟩
  refine ⟨runs,slack,cut,?_,fun J c hc ht => ?_,site true,site false⟩
  · rintro (_ | _) (_ | _) hij c hc ⟨o1,o2,he⟩
    · exact hij rfl
    · exact apart hc ⟨o1,o2,he⟩
    · exact apart hc ⟨o2,o1,he.symm⟩
    · exact hij rfl
  · have hB' : τ*S.B r ≤ S.B r := mul_le_of_le_one_left hB hτ
    obtain ⟨r1,r2,r3⟩ := h.room
    have h0 : (0:ℝ) ≤ (d.H:ℝ)-o.1 := by linarith
    have on0 : (about d o (p J)).On none (before 0) := by
      refine ⟨before_layer _ _,?_,?_⟩
      · rw [(runs J).1.2.1]
        exact Interior.cyl_before (show -o.1 ≤ 0 by linarith)
      · rw [(runs J).1.2.2]
        exact Interior.cyl_before h0
    have := (long_control hA' (runs J) (by linarith [slack J]) (runs J)
      (show r ≤ (d.H:ℝ) by linarith) r3 h.sites hP ⟨before 0,on0,by
        change |(0:ℝ)| ≤ 8*r
        rw [abs_zero]; positivity,by
        change |((about d o (p J)).site (before 0):ℝ)| ≤ 1*S.W r
        rw [one_mul]
        exact (cut J).trans hW⟩).1 c hc ht
    exact this.trans (mul_le_mul_of_nonneg_right hK (by linarith))

/-! ### The lines -/

section Lines

variable (p : Bool → History) (a : Bool → ℝ) (X : AxisZ)

lemma about_cost (q : History) {b c : Layer} :
    cost v ((about d o q).restrict (moveLayer ((d.H:ℝ)-o.1) b) (moveLayer ((d.H:ℝ)-o.1) c)) =
      cost v (q.restrict b c) := Refill.Films.subprice

lemma place_eq (J : Bool) (u x : ℝ) (hx : x = u*r) :
    Matching.place S r d o p J u = ((about d o (p J)).site (before x):ℝ)/S.W r := by
  subst hx
  rw [about_site,Int.cast_sub]
  rfl

lemma rest_eq (hp : ∀ J, Anchor.path m (pre d.H) (pre 0) (p J)) (J : Bool) (u x : ℝ)
    (hx : x = u*r) :
    Matching.rest S v r d o p J u = tail v (about d o (p J)) x/S.B r := by
  subst hx
  have e : (about d o (p J)).last = moveLayer ((d.H:ℝ)-o.1) (pre 0) := by
    rw [← (hp J).2.2]; rfl
  rw [tail,e,← about_layer (d := d) (o := o),about_cost]
  rfl

lemma tail_eq (hp : ∀ J, Anchor.path m (pre d.H) (pre 0) (p J)) (J : Bool) (u x : ℝ)
    (hx : x = u*r) :
    Matching.tail S v r d o p J u =
      aft v (S.B r) (tail v (about d o (p true)) 0) (about d o (p J)) x := by
  rw [Matching.tail,rest_eq p hp J u x hx,rest_eq p hp true 0 0 (by ring),aft,sub_div]

lemma head_eq (hp : ∀ J, Anchor.path m (pre d.H) (pre 0) (p J)) (J : Bool) (u x : ℝ)
    (hx : x = u*r) :
    Matching.head S v r d m o p a J u =
      leadAt S v r (tail v (about d o (p true)) 0) (onAxis (Sys d m o) X)
        (fun J => about d o (p J)) a J x := by
  subst hx
  have e : (about d o (p J)).first = moveLayer ((d.H:ℝ)-o.1) (pre d.H) := by
    rw [← (hp J).2.1]; rfl
  have c : classCost (onAxis (Sys d m o) X) v J =
      v*d.H - Windows.best (Sys d m o) J := by
    change v*((d.H:ℝ)-o.1+o.1) - Windows.best (Sys d m o) J = _
    rw [sub_add_cancel]
  rw [Matching.head,rest_eq p hp true 0 0 (by ring),leadAt,lead,c]
  rw [e,← about_layer (d := d) (o := o),about_cost,← add_div]
  rfl

/-- The lines of E:sh-match-2 are the lines drawn from the witnesses. -/
theorem lines_eq (hp : ∀ J, Anchor.path m (pre d.H) (pre 0) (p J)) (i : Fin 4) :
    Matching.lines S v r d m o p a i =
      drawnLines S v r (tail v (about d o (p true)) 0) (tail v (about d o (p true)) 0)
        (onAxis (Sys d m o) X) (onAxis (Sys d m o) X) (fun J => about d o (p J))
        (fun J => about d o (p J)) a a meetAt 0 i := by
  have hl (j : Fin 2) : Matching.left j = cls j := by fin_cases j <;> rfl
  have hm (j : Fin 2) : Matching.mark j = meetAt (cls j) := by
    fin_cases j <;> simp [Matching.mark,meetAt,cls]
  funext j
  match i with
  | 0 =>
    change Fin 2 at j
    change (_,_,_) = (_,_,_)
    rw [hl,hm,place_eq p _ _ (-(2*r)) (by ring),head_eq p a X hp _ _ (-(2*r)) (by ring)]
  | 1 =>
    change Fin 2 at j
    change (_,_,_) = (_,_,_)
    rw [hl,hm,place_eq p _ _ (-(r/2)) (by ring),head_eq p a X hp _ _ (-(r/2)) (by ring)]
  | 2 =>
    change (_,_,_) = (_,_,_)
    rw [place_eq p _ _ (r/2) (by ring),tail_eq p hp _ _ (r/2) (by ring)]
  | 3 =>
    change (_,_,_) = (_,_,_)
    rw [place_eq p _ _ (2*r) (by ring),tail_eq p hp _ _ (2*r) (by ring)]

end Lines

end TetrominoDeposition.Sh.Upright.MatchPort

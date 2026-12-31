/-
Le Chen. T:sh-order, I11d. P:sh-bar-count, A4. Payment losses on excursions and
confinement by induction on the path length. Adapted from
Shells.Count.{ExcPart,ExcLoss,ExcClip,ExcBounds,ExcHalves,ExcEscape,ExcProof,Outer}. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCountProofOriginal
public import TetrominoDeposition.Shells.Count.ExcPart
public import TetrominoDeposition.Shells.Count.ExcFrontier

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Counting

open Shells
open Cell (AxisZ Tag)
open Shells.Count (Face Rewards whole Narrow Early InBox Centre Packed Exterior Tests
  MeasurableFace MeasurableRewards tally Moment)

open Shells.Count (Room entrance exitLayer window_start window_stop)
open Shells.Count (exc_decompose)
open Shells.Count.Exc (Portion length_cut length_pos lower upper post_eq step_window
  post_form visits first_exit last_entry extra extra_finite old_of_empty old_cut added_sites)

section

open Diameter (splice_restrict splice_start splice_before_lt_after)

namespace Exc

variable {X : AxisZ} {u b : ℝ} {p q : History} {a : Layer}

lemma add_join (ha : p.last = q.first) (v : ℝ) :
    centred v (p.join q) = centred v p + centred v q := by
  simp only [centred_eq,pay_join]
  dsimp only [History.duration,History.join]
  rw [ha]
  ring

lemma add_cut (h : Cutting X) (hp : p.Valid X none) (ha : p.On none a) (v : ℝ) :
    centred v p = centred v (p.restrict p.first a) + centred v (p.restrict a p.last) := by
  rw [← add_join rfl,h.2.1 _ _ hp _ ha]

end Exc

end

section

open Diameter (splice_restrict splice_start splice_before_lt_after)

namespace Exc

variable {X : AxisZ} {v W L u b y : ℝ} {i j k : ℤ} {p : History}

def Loss (X : AxisZ) (v W L u b y : ℝ) : Prop :=
  ∀ q, Common.Segment u b y (3*W) X q →
    W ≤ |(q.displacement:ℝ)| → centred v q ≤ -4*L

lemma near (hw : 2 ≤ W) (hi : i ∈ siteWindow y (W+1)) : i ∈ siteWindow y (3*W) := by
  change |(i:ℝ)-y| ≤ W+1 at hi
  change |(i:ℝ)-y| ≤ 3*W
  exact hi.trans (by linarith only [hw])

lemma wide (hw : 2 ≤ W) (hi : i ∈ siteWindow y (3*W)) : i ∈ siteWindow y (4*W) := by
  change |(i:ℝ)-y| ≤ 3*W at hi
  change |(i:ℝ)-y| ≤ 4*W
  exact hi.trans (by linarith only [hw])

lemma edge_distance (hw : 2 ≤ W) (hi : i ∈ siteWindow y (W+1))
    (hk : k ∉ siteWindow y (3*W)) (hs : |(k:ℝ)-j| ≤ 1) :
    W ≤ |(j:ℝ)-i| := by
  change |(i:ℝ)-y| ≤ W+1 at hi
  have he : 3*W < |(k:ℝ)-y| := lt_of_not_ge hk
  linarith only [he,hs,hi,hw,abs_sub_le (k:ℝ) j y,abs_sub_le (j:ℝ) i y]

lemma loss_left (hw : 2 ≤ W) (hd : Loss X v W L u b y)
    (hp : Portion X u b p) (hc : p.Confined none (siteWindow y (3*W)))
    (hi : p.start ∈ siteWindow y (W+1)) (hk : k ∉ siteWindow y (3*W))
    (hs : |(k:ℝ)-p.finish| ≤ 1) : centred v p ≤ -4*L ∧ p.finish ∈ siteWindow y (4*W) := by
  refine ⟨hd p ⟨hp.1,hp.2.1,hp.2.2,hc⟩ ?_,wide hw ?_⟩
  · rw [History.displacement,Int.cast_sub]
    exact edge_distance hw hi hk hs
  · exact hc _ ⟨hp.1.2.1,hp.1.2.2.1,le_rfl⟩

lemma loss_right (h : Cutting X) (hw : 2 ≤ W) (hd : Loss X v W L u b y)
    (hp : Portion X u b p) (hc : p.Confined none (siteWindow y (3*W)))
    (hj : p.finish ∈ siteWindow y (W+1)) (hk : k ∉ siteWindow y (3*W))
    (hs : |(k:ℝ)-p.start| ≤ 1) : centred v p ≤ -4*L ∧ p.start ∈ siteWindow y (4*W) := by
  refine ⟨hd p ⟨hp.1,hp.2.1,hp.2.2,hc⟩ ?_,wide hw ?_⟩
  · rw [History.displacement,Int.cast_sub,abs_sub_comm]
    exact edge_distance hw hj hk hs
  · rw [splice_start h hp.1]
    exact hc _ ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩

end Exc

end

section

open Diameter (splice_restrict splice_start splice_before_lt_after)

namespace Exc

variable {X Y : AxisZ} {v W L u b y : ℝ} {p : History}

lemma clip_left (hx : Cutting X) (hy : Cutting Y) (hw : 2 ≤ W)
    (hd : Loss Y v W L u b y) (hp : Portion Y u b p) (ho : p.Valid X none)
    (hi : p.start ∈ siteWindow y (W+1)) (hj : p.finish ∉ siteWindow y (3*W)) :
    ∃ q, Portion X u b q ∧ q.last = p.last ∧ q.finish = p.finish ∧
      q.start ∈ siteWindow y (4*W) ∧ centred v p ≤ centred v q - 4*L := by
  obtain ⟨t,hl,hr,hk,hc⟩ := first_exit hy hp.1 (near hw hi) hj
  have ha : p.On none (before t) :=
    ⟨.inl rfl,hl,(splice_before_lt_after t).le.trans hr⟩
  have hx' : Portion X u b p := ⟨ho,hp.2⟩
  obtain ⟨hq,hq₁,hq₂⟩ := hx'.right hx ha
  obtain ⟨hf,hf₁,hf₂⟩ := hp.left hy ha
  obtain ⟨hb,hw'⟩ := loss_left hw hd hf hc (hf₁.symm ▸ hi) hk (by
    rw [hf₂]
    exact Count.Exc.step hy hp.1 hl hr)
  refine ⟨_,hq,rfl,hq₂,?_,?_⟩
  · rw [hq₁,← hf₂]
    exact hw'
  · rw [add_cut hy hp.1 ha v]
    linarith only [hb]

lemma clip_right (hx : Cutting X) (hy : Cutting Y) (hw : 2 ≤ W)
    (hd : Loss Y v W L u b y) (hp : Portion Y u b p) (ho : p.Valid X none)
    (hi : p.start ∉ siteWindow y (3*W)) (hj : p.finish ∈ siteWindow y (W+1)) :
    ∃ q, Portion X u b q ∧ q.first = p.first ∧ q.start = p.start ∧
      q.finish ∈ siteWindow y (4*W) ∧ centred v p ≤ centred v q - 4*L := by
  obtain ⟨t,hl,hr,hk,hc⟩ := last_entry hy hp.1 hi (near hw hj)
  have ha : p.On none (after t) :=
    ⟨.inr (.inl rfl),hl.trans (splice_before_lt_after t).le,hr⟩
  have hx' : Portion X u b p := ⟨ho,hp.2⟩
  obtain ⟨hq,hq₁,hq₂⟩ := hx'.left hx ha
  obtain ⟨hf,hf₁,hf₂⟩ := hp.right hy ha
  obtain ⟨hb,hw'⟩ := loss_right hy hw hd hf hc (hf₂.symm ▸ hj) hk (by
    rw [hf₁,abs_sub_comm]
    exact Count.Exc.step hy hp.1 hl hr)
  refine ⟨_,hq,rfl,hq₁,?_,?_⟩
  · rw [hq₂,← hf₁]
    exact hw'
  · rw [add_cut hy hp.1 ha v]
    linarith only [hb]

end Exc

end

section

open Diameter (splice_restrict splice_start splice_before_lt_after)

namespace Exc

structure Bounds (X Y : AxisZ) (v W L u b y : ℝ) : Prop where
  cutX : Cutting X
  cutY : Cutting Y
  keep : ∀ t z, Launch X t z → Launch Y t z
  added : ∀ t z, Launch Y t z → ¬ Launch X t z →
    t ∈ Ioo u (u+b) ∧ z.1 ∈ siteWindow y W
  width : 2 ≤ W
  pos : 0 < L
  loss : Loss Y v W L u b y
  stay : ∀ q, Common.Segment u b y (3*W) Y q → centred v q ≤ L
  old : ∀ q, Portion X u b q → q.start ∈ siteWindow y (4*W) →
    q.finish ∈ siteWindow y (4*W) → centred v q ≤ L

def Short (Y : AxisZ) (v W L u b y : ℝ) (n : ℕ) : Prop :=
  ∀ p : History, p.steps.length < n → Portion Y u b p → p.start ∈ siteWindow y (W+1) →
    p.finish ∈ siteWindow y (W+1) → centred v p ≤ L

variable {X Y : AxisZ} {v W L u b y : ℝ} {p q : History}

lemma Bounds.join (D : Bounds X Y v W L u b y)
    (hp : Portion X u b p) (hq : Portion X u b q)
    (ha : p.last = q.first) (he : p.finish = q.start)
    (hi : p.start ∈ siteWindow y (4*W)) (hj : q.finish ∈ siteWindow y (4*W)) :
    centred v p + centred v q ≤ L := by
  have hp' : p.Across X none p.first p.last := ⟨hp.1,rfl,rfl⟩
  have hq' : q.Across X none p.last q.last := ⟨hq.1,ha.symm,rfl⟩
  obtain ⟨hr,hf⟩ := Diameter.splice_two D.cutX hp' hq' he
  rw [← add_join ha]
  exact D.old (p.join q) ⟨hr.1,hp.2.1,hq.2.2⟩ hi (hf.symm ▸ hj)

end Exc

end

section

open Diameter (splice_restrict splice_start splice_before_lt_after)

namespace Exc

variable {X Y : AxisZ} {v W L u b y : ℝ} {p : History} {n : ℕ}

lemma Bounds.left (D : Bounds X Y v W L u b y) (hs : Short Y v W L u b y n)
    (hp : Portion Y u b p) (hn : p.steps.length < n)
    (hi : p.start ∈ siteWindow y (W+1)) (hj : p.finish ∉ siteWindow y (3*W)) :
    ∃ q, Portion X u b q ∧ q.last = p.last ∧ q.finish = p.finish ∧
      q.start ∈ siteWindow y (4*W) ∧ centred v p ≤ centred v q - 3*L := by
  rcases exc_decompose D.cutY D.keep D.added hp.1 with ho|⟨a,c,_,hc,hw,_,_,_,h,_,ho⟩
  · obtain ⟨q,hq,he,hf,hw,hb⟩ := clip_left D.cutX D.cutY D.width D.loss hp ho hi hj
    exact ⟨q,hq,he,hf,hw,by linarith only [hb,D.pos]⟩
  have hh : p.On none c := ⟨hc,hw.1.trans hw.2.1,hw.2.2⟩
  obtain ⟨hl,h₁,h₂⟩ := hp.left D.cutY hh
  obtain ⟨hr,h₃,h₄⟩ := hp.right D.cutY hh
  have hk := length_cut D.cutY hp.1 hh
  have hv := hs _ (show (p.restrict p.first c).steps.length < n by omega) hl
    (h₁.symm ▸ hi) (h₂.symm ▸ h)
  obtain ⟨q,hq,he,hf,hw',hb⟩ := clip_left D.cutX D.cutY D.width D.loss hr ho
    (h₃.symm ▸ h) (h₄.symm ▸ hj)
  refine ⟨q,hq,he,hf.trans h₄,hw',?_⟩
  rw [add_cut D.cutY hp.1 hh v]
  linarith only [hb,hv]

lemma Bounds.right (D : Bounds X Y v W L u b y) (hs : Short Y v W L u b y n)
    (hp : Portion Y u b p) (hn : p.steps.length < n)
    (hi : p.start ∉ siteWindow y (3*W)) (hj : p.finish ∈ siteWindow y (W+1)) :
    ∃ q, Portion X u b q ∧ q.first = p.first ∧ q.start = p.start ∧
      q.finish ∈ siteWindow y (4*W) ∧ centred v p ≤ centred v q - 3*L := by
  rcases exc_decompose D.cutY D.keep D.added hp.1 with ho|⟨a,c,ha,_,hw,_,_,h,_,ho,_⟩
  · obtain ⟨q,hq,he,hf,hw,hb⟩ := clip_right D.cutX D.cutY D.width D.loss hp ho hi hj
    exact ⟨q,hq,he,hf,hw,by linarith only [hb,D.pos]⟩
  have hh : p.On none a := ⟨ha,hw.1,hw.2.1.trans hw.2.2⟩
  obtain ⟨hl,h₁,h₂⟩ := hp.left D.cutY hh
  obtain ⟨hr,h₃,h₄⟩ := hp.right D.cutY hh
  have hk := length_cut D.cutY hp.1 hh
  have hv := hs _ (show (p.restrict a p.last).steps.length < n by omega) hr
    (h₃.symm ▸ h) (h₄.symm ▸ hj)
  obtain ⟨q,hq,he,hf,hw',hb⟩ := clip_right D.cutX D.cutY D.width D.loss hl ho
    (h₁.symm ▸ hi) (h₂.symm ▸ h)
  refine ⟨q,hq,he,hf.trans h₁,hw',?_⟩
  rw [add_cut D.cutY hp.1 hh v]
  linarith only [hb,hv]

end Exc

end

section

open Diameter (splice_restrict splice_start splice_before_lt_after)

namespace Exc

variable {X Y : AxisZ} {v W L u b y : ℝ} {p : History} {n : ℕ}

lemma Bounds.escape (D : Bounds X Y v W L u b y) (hs : Short Y v W L u b y n)
    (hp : Portion Y u b p) (hn : p.steps.length ≤ n)
    (hi : p.start ∈ siteWindow y (W+1)) (hj : p.finish ∈ siteWindow y (W+1))
    (he : ¬ p.Confined none (siteWindow y (3*W))) : centred v p < 0 := by
  unfold History.Confined at he
  push Not at he
  obtain ⟨a,ha,hk⟩ := he
  obtain ⟨hl,h₁,h₂⟩ := hp.left D.cutY ha
  obtain ⟨hr,h₃,h₄⟩ := hp.right D.cutY ha
  have hl₀ : 0 < (p.restrict p.first a).steps.length := by
    apply length_pos
    rw [h₁,h₂]
    exact fun h => hk (h ▸ near D.width hi)
  have hr₀ : 0 < (p.restrict a p.last).steps.length := by
    apply length_pos
    rw [h₃,h₄]
    exact fun h => hk (h.symm ▸ near D.width hj)
  have hh := length_cut D.cutY hp.1 ha
  obtain ⟨q,hq,hq₁,hq₂,hq₃,hq₄⟩ := D.left hs hl (by omega)
    (h₁.symm ▸ hi) (h₂.symm ▸ hk)
  obtain ⟨r,hr',hr₁,hr₂,hr₃,hr₄⟩ := D.right hs hr (by omega)
    (h₃.symm ▸ hk) (h₄.symm ▸ hj)
  have ha' : q.last = r.first := hq₁.trans hr₁.symm
  have hb : q.finish = r.start := (hq₂.trans h₂).trans (hr₂.trans h₃).symm
  have hc := D.join hq hr' ha' hb hq₃ hr₃
  rw [add_cut D.cutY hp.1 ha v]
  linarith only [hq₄,hr₄,hc,D.pos]

/-- Split at any outside layer. Each side contains at least one decision,
so both bounds needed in the escape argument apply to shorter histories. -/
lemma Bounds.short (D : Bounds X Y v W L u b y) (n : ℕ) : Short Y v W L u b y n := by
  induction n with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro q hn hq hi hj
    by_cases hc : q.Confined none (siteWindow y (3*W))
    · exact D.stay q ⟨hq.1,hq.2.1,hq.2.2,hc⟩
    · exact (D.escape ih hq (Nat.le_of_lt_succ hn) hi hj hc).le.trans D.pos.le

end Exc

end

section

open Diameter (splice_restrict splice_start splice_before_lt_after)

variable {X Y : AxisZ} {v B W C u y b L h : ℝ}

/-- The excursion test uses the old score bound only for paths between
points in the large rectangle, with no restriction between the endpoints. -/
lemma exc_confined (hx : Cutting X) (hy : Cutting Y)
    (hm : ∀ t z, Launch X t z → Launch Y t z)
    (hn : ∀ t z, Launch Y t z → ¬ Launch X t z →
      t ∈ Ioo u (u+b) ∧ z.1 ∈ siteWindow y W)
    (hw : 2 ≤ W) (hL : 0 < L) (hc : 4*(C*B) ≤ L)
    (hr : Addition.Requirements v B W (100*C) u y b L h Y)
    (hold : ∀ p : History, p.Valid X none → before u ≤ p.first → p.last ≤ after (u+b) →
      p.start ∈ siteWindow y (4*W) → p.finish ∈ siteWindow y (4*W) →
      centred v p ≤ 4*(C*B)) :
    ∀ p : History, p.Valid Y none → before u ≤ p.first → p.last ≤ after (u+b) →
      p.start ∈ siteWindow y (W+1) → p.finish ∈ siteWindow y (W+1) →
      0 ≤ centred v p → p.Confined none (siteWindow y (3*W)) := by
  have D : Exc.Bounds X Y v W L u b y :=
    ⟨hx,hy,hm,hn,hw,hL,hr.2.2.2,hr.2.1,
      fun q hq hi hj => (hold q hq.1 hq.2.1 hq.2.2 hi hj).trans hc⟩
  intro p hp hl hu hi hj he
  by_contra hout
  exact he.not_gt (D.escape (D.short p.steps.length) ⟨hp,hl,hu⟩ le_rfl hi hj hout)

end

section

open Diameter

variable {X Y : AxisZ} {v N r B W C b L h K : ℝ} {z : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}
variable {a' c' : Layer} {i k l : ℤ} {s t m n y : ℝ} {J : Set ℤ}

variable {z' : Centre} {u : ℝ} {w : History}

lemma Original.prefix_suffix (o : Original v N r B W C z X f j m p)
    (hx : Cutting X) (hr : Room N r z)
    {i' k' : ℤ} {d e : ℝ}
    (ha : IsLayer none a) (hc : IsLayer none c)
    (hi : InBox r W z (time a) i) (hk : InBox r W z (time c) k)
    (hs : (f j).1 i' = ↑s) (ht : (f j).2 k' = ↑t)
    (hu : Ride v X (before 0) a i' i d q) (hw : Ride v X c (after N) k k' e w) :
    s + t + d + e + v*N ≤ m + 4*(C*B) := by
  obtain ⟨hl,hr',s',t',hs',ht',hd⟩ := o.outer hx hr
  obtain ⟨_,he,_⟩ := link_ride (o.mid.2 _ ha _ hi).2 (replay_refl X)
  obtain ⟨_,hf,_⟩ := link_ride (o.mid.2 _ hc _ hk).1 (replay_refl X)
  have hu' := charge_upper o.top hs ht' ((hu.join he hx).join hr' hx)
  have hw' := charge_upper o.top hs' ht ((hl.join hf hx).join hw hx)
  linarith only [hd,hu',hw']

def Core (z : Centre) (b W : ℝ) (Y : AxisZ) (q : History) :=
  q.Valid Y none ∧ before z.1 ≤ q.first ∧ q.last ≤ after (z.1+b) ∧
  q.start ∈ siteWindow z.2 (W+1) ∧ q.finish ∈ siteWindow z.2 (W+1)

/-- Only the first and last new decisions used need to be located. -/
lemma Original.outer_bound (o : Original v N r B W C z X f j m p)
    (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hn : IsGreatest (Scores N Y f j) n)
    (hq : Near N Y f j s q) (hu : s < n-m) :
    ∃ a c, IsLayer none a ∧ IsLayer none c ∧ q.Within a c ∧
      Core z b W Y (q.restrict a c) ∧
      n - m - s - 4*(C*B) ≤ centred v (q.restrict a c) := by
  obtain ⟨hq',α,β,hα,hβ,hd⟩ := charge_of_contender hn hq v
  rcases exc_decompose g.cutNew g.mono g.extra hq'.1 with hx|hh
  · have hh := charge_upper o.top hα hβ
      (show Ride v X (before 0) (after N) q.start q.finish (centred v q) q from
        ⟨⟨hx,hq'.2⟩,rfl,rfl,le_rfl⟩)
    linarith only [hu,hh,hd]
  obtain ⟨a,c,ha,hc,hw,hl,hr',hi,hk,hx,hx'⟩ := hh
  obtain ⟨hl',hr'',he⟩ := whole_split g.cutNew hq' ha hc hw v
  obtain ⟨hw',hi',hk'⟩ := splice_restrict g.cutNew hq'.1 ha hc hw
  have hlow : z.1 ≤ time a := Interior.time_mono hl
  have hhigh : time c ≤ z.1+b := Interior.time_mono hr'
  have hac := Interior.time_mono hw.2.1
  have hu' := o.prefix_suffix g.cutOld hr ha hc
    (g.place hr.pos ⟨hlow,hac.trans hhigh⟩ hi) (g.place hr.pos ⟨hlow.trans hac,hhigh⟩ hk)
    hα hβ (q := pre q a) (w := post q c)
    ⟨⟨hx,hl'.path.2⟩,hl'.start,hl'.finish,hl'.gain⟩
    ⟨⟨hx',hr''.path.2⟩,hr''.start,hr''.finish,hr''.gain⟩
  exact ⟨a,c,ha,hc,hw,⟨hw'.1,hl,hr',hi'.symm ▸ hi,hk'.symm ▸ hk⟩,
    by linarith only [hu',hd,he]⟩

end

end TetrominoDeposition.Sh.Upright.Counting

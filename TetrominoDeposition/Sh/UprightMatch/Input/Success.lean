/-
Le Chen. T:sh-order, I14c, the input of J2. One event of the
auxiliary sample serves the diagonal and almost every admitted filling.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Input.Typical
public import TetrominoDeposition.Sh.UprightMatch.Input.Retained
public import TetrominoDeposition.Sh.SquareMatch.Assembly.Success

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Upright.Matching.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies Tag fillAt)
open Upright.Cuts (Data eta)

universe u

open SquareMatch.Build (count_bad unchanged)

variable {t : Swap.Trial} {F : Design} {G : Set Pairs} {j : ℕ} {x y : Pairs} {v : ℝ}

variable {A : Type} [MeasurableSpace A] {κ : Measure A} {c : Swap.Changes A}
  {C p η : ℝ} {extra : ℕ → Set (Clock × Clock)}

/-- The conclusion of W3 for every system with the list and the cut of the
copy k and the clocks Z in the assignment (k,l). -/
def Response (t : Swap.Trial) (j : ℕ) (x : Pairs) (Z : Copies) : Prop :=
  ∀ (k l : Bool) (s : System), Windows.Admissible s → s.hor = (original t x k).hor →
    s.list = (original t x k).list → s.cut = (original t x k).cut →
    Sees (Exchange.Match.assigned t.B.S (radius j) t.B.D Z k l) s →
    Works t j s ∧ Arrays (windows t.B j) (original t x l) s

lemma apply_response (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hy : Point t F G y) (he : y.1 = x.1) (h : Response t j x (t.viewAt y)) (k l : Bool) :
    Works t j (assigned t j y k l) ∧
      Arrays (windows t.B j) (original t x l) (assigned t j y k l) := by
  have hc : (if k = l then y else t.M.swap t.T (t.B.box j) y).1 = x.1 := by
    split
    · exact he
    · exact (op.cuts _ _ y.2).1.trans he
  refine h k l _ ?_ rfl rfl (congrArg (side k) hc)
    (sees_assigned op hy.plain.clean hy.direct.1 (hy.swapped j).1 k l)
  unfold assigned
  split
  · exact hy.direct.2 k
  · exact (hy.swapped j).2 k

/-- For every filling which is admitted before the change. -/
def Answer (t : Swap.Trial) (F : Design) (v : ℝ) (j : ℕ) (x y : Pairs) : Prop :=
  ∀ f : Copies, Admitted F.E F.Φ t.B.S v (radius j) t.B.D t.B.h ((t.n : ℝ)^(6 : ℝ))
      (fillAt (t.B.hole j) (t.viewAt x) f) →
    Response t j x (fillAt (t.B.hole j) (t.viewAt y) f)

/-- Filling the hole by the clocks already there gives the diagonal. -/
lemma diagonal_of (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hg : t.B.Geometry) (hn : t.Near j y x) (he : y.1 = x.1) (hy : Point t F G y)
    (hp : Admitted F.E F.Φ t.B.S v (radius j) t.B.D t.B.h ((t.n : ℝ)^(6 : ℝ)) (t.viewAt x))
    (h : Answer t F v j x y) : diagonal t j x y := by
  have self : t.Near j x x := fun _ _ _ _ => Iff.rfl
  have resp := h (t.viewAt x) (by rwa [unchanged hg self])
  rw [unchanged hg hn] at resp
  intro k
  simpa only [assigned,ite_true] using (apply_response op hy he resp k k).2

def Wins (t : Swap.Trial) (j : ℕ) (x y : Pairs) : Prop :=
  diagonal t j x y ∧
    ∀ᵐ f ∂t.M.fresh, (patch t j).fill x f ∈ t.shells j →
      let u := (patch t j).fill y f
      ∀ k l, Works t j (assigned t j u k l) ∧
        Arrays (windows t.B j) (original t x l) (assigned t j u k l)

lemma wins (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hg : t.B.Geometry) (hρ : t.B.ρ < 1/2) (hn : 1 ≤ (t.n : ℝ))
    (ht : AllTests t.B F v t.n) (hj : j ∈ t.indices) (hs : x ∈ t.shells j)
    (hx : Stable t F G x) (hy : Stable t F G y) (he : y.1 = x.1)
    (hnear : t.Near j y x) (h : Answer t F v j x y) : Wins t j x y := by
  have hp := admits op hρ hn ht hx.point.plain hj hs
  refine ⟨diagonal_of op hg hnear he hy.point hp h,?_⟩
  filter_upwards [hx.filled j,hy.filled j] with f hf hf'
  intro hsf
  have hp' := admits op hρ hn ht hf.1.plain hj hsf
  rw [hf.2] at hp'
  have resp := h (values f) hp'
  rw [← hf'.2] at resp
  exact apply_response op hf'.1 ((op.cuts (t.B.hole j) y f).2.trans he) resp

def GoodLevel (t : Swap.Trial) (F : Design) (x : Pairs) (k : Bool) (j : ℕ) : Prop :=
  Meets t.B F (data t k) (Swap.counts (side k x.2)) (side k x.1) j

lemma exceptions (hx : Both t F x) :
    ∃ bad ⊆ t.indices, 25 * bad.card ≤ t.indices.card ∧
      ∀ j ∈ t.indices, j ∉ bad → ∀ k, GoodLevel t F x k j := by
  let q := GoodLevel t F x
  refine ⟨t.indices.filter fun j => ¬(q true j ∧ q false j),
    Finset.filter_subset _ _,count_bad t.indices q (fun k => (hx k).2.2),?_⟩
  intro j hj hbad k
  have h : q true j ∧ q false j := by
    by_contra hh
    exact hbad (Finset.mem_filter.mpr ⟨hj,hh⟩)
  cases k
  · exact h.2
  · exact h.1

/-- Tests 1–3 and the lines of W1 for the two originals, with one pair of
witnesses in each. -/
lemma passes (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hρ : t.B.ρ < 1/2) (hn : 1 ≤ (t.n : ℝ)) (ht : AllTests t.B F v t.n)
    (hw : RadiusAt (F.at t.B) t.B.S v (radius j)) (hx : Both t F x) (hy : Point t F G x)
    (hj : j ∈ t.indices) (hm : ∀ k, GoodLevel t F x k j) (hs : x ∈ t.shells j) :
    ∃ O : Originals, (∀ k, O.system k = original t x k) ∧
      O.Pass (F.at t.B) t.B.S v (radius j) t.L ((t.n : ℝ)^(6 : ℝ)) (t.viewAt x) := by
  have h0 := admits op hρ hn ht hy.plain hj hs
  choose p a wit using fun k => (hx k).1.2
  have see (k : Bool) : Sees (side k (t.viewAt x)) (original t x k) := sees hy.direct.1 k
  refine ⟨⟨data t,fun k => Swap.counts (side k x.2),fun k => side k x.1,p,a⟩,fun _ => rfl,
    h0,see,fun k => (hx k).1.1 j hj,hm,wit,fun k => ?_⟩
  have hk := h0 k k
  rw [Exchange.Match.assigned_self] at hk
  exact hw.1 _ _ _ _ _ _ _ _ hk (see k) ((hx k).1.1 j hj) (wit k) (hm k)

/-- One measurable set works for every admitted filling, also after
excluding the samples on which the changed clocks are not typical. -/
theorem successful (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hg : t.B.Geometry) (hρ : t.B.ρ < 1/2) (hn : 1 ≤ (t.n : ℝ))
    (ht : AllTests t.B F v t.n) (hw : RadiusAt (F.at t.B) t.B.S v (radius j))
    (hp : Packet t.B F t.M v t.n p C η κ c extra)
    (hx : Both t F x) (hy : Typical t F G v p κ c extra x) (hj : j ∈ t.indices)
    (hm : ∀ k, GoodLevel t F x k j) (hs : x ∈ t.shells j) (he : t.lenses x ∈ extra j) :
    ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal p ≤ κ H ∧
      ∀ a ∈ H, Wins t j x (t.change c j x a) := by
  obtain ⟨O,hO,hP⟩ := passes op hρ hn ht hw hx hy.xgood.point hj hm hs
  obtain ⟨H,hH,hprob,Hs⟩ := hy.rewards j hj he O _ _ hP
  obtain ⟨N,hN,mN,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp (hy.changed j hj))
  refine ⟨H \ N,hH.diff mN,by rwa [measure_sdiff_null hz],?_⟩
  rintro a ⟨ha,han⟩
  have hok : t.exactAt c j x a ∧ Stable t F G (t.change c j x a) :=
    not_not.mp fun hnot => han (hN hnot)
  refine wins op hg hρ hn ht hj hs hy.xgood hok.2 rfl
    (Swap.Trial.near_change hp.changes hj hok.1) ?_
  intro f hf k l s h1 h2 h3 h4 hsee
  have heq : t.viewAt (t.change c j x a) = values (c j (t.lenses x) a) :=
    congrArg values hok.1.2
  rw [heq] at hsee
  obtain ⟨g1,g2,g3⟩ := Hs a ha f hf k l s
    ⟨h1,by rw [hO]; exact h2,by rw [hO]; exact h3,by rw [hO]; exact h4,hsee⟩
  rw [hO] at g3
  exact ⟨⟨h1,g1,g2⟩,g3⟩

/-- The original windows need no meeting test. -/
lemma works (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hρ : t.B.ρ < 1/2) (hn : 1 ≤ (t.n : ℝ)) (ht : AllTests t.B F v t.n)
    (hw : RadiusAt (F.at t.B) t.B.S v (radius j))
    (hx : Both t F x) (hy : Point t F G x) (hj : j ∈ t.indices)
    (hs : x ∈ t.shells j) (k : Bool) : Works t j (original t x k) := by
  have hk := admits op hρ hn ht hy.plain hj hs k k
  rw [Exchange.Match.assigned_self] at hk
  have ready := (hx k).1.1 j hj
  obtain ⟨g1,g2⟩ := hw.2.1 _ _ _ _ _ _ hk (sees hy.direct.1 k) ready
  exact ⟨ready.admissible,g1,g2⟩

end TetrominoDeposition.Sh.Upright.Matching.Build

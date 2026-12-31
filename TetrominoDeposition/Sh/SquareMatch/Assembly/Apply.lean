/- Le Chen. Apply one successful draw both with and without a new filling. -/
module

public import TetrominoDeposition.Sh.SquareMatch.Assembly.Typical

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Anchor Swap.Restore
open Cell (fillAt Tag)

variable {t : Swap.Trial} {F : Design} {G : Set Pairs} {τ : Measure Cut}
  {j : ℕ} {x y : Pairs} {v : ℝ}

variable {A : Type} [MeasurableSpace A] {κ : Measure A} {c : Swap.Changes A}
  {C p η : ℝ} {extra : ℕ → Set (Clock × Clock)} {a : A}

/-- The original cuts and the assigned output. The statement only needs
the lists and arrays, and so does not retain the shift in the best score. -/
def Response (t : Swap.Trial) (j : ℕ) (x : Pairs) (Z : Copies) : Prop :=
  ∀ (k l : Bool) (m : Counts),
    let s := Refill.trial (specimen t k) m (side k x.1)
    s.Valid → s.Quiet →
    Sees (Match.assigned t.B.S (radius j) t.B.D Z k l) s →
    t.Works j s ∧ Swap.Trial.Arrays (t.B.windows j) (t.original x l) s

lemma apply_response (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hy : Point t F G y) (he : y.1 = x.1) (h : Response t j x (t.viewAt y)) (k l : Bool) :
    t.Works j (t.assigned j y k l) ∧
      Swap.Trial.Arrays (t.B.windows j) (t.original x l) (t.assigned j y k l) := by
  obtain ⟨m,eq⟩ := assignment (j := j) (x := y) op k l
  rw [he] at eq
  have hv : (t.assigned j y k l).Valid ∧ (t.assigned j y k l).Quiet := by
    unfold Swap.Trial.assigned
    split
    · exact hy.direct k
    · exact hy.swapped j k
  have hs := sees_swap op hy.plain.clean hy.direct (hy.swapped j) k l
  rw [eq] at hv hs ⊢
  exact h k l m hv.1 hv.2 hs

def Answer (t : Swap.Trial) (F : Design) (v : ℝ) (j : ℕ) (x y : Pairs) : Prop :=
  ∀ f : Copies, Pass t F v j (fillAt (t.B.hole j) (t.viewAt x) f) →
    Response t j x (fillAt (t.B.hole j) (t.viewAt y) f)

lemma unchanged (hg : t.B.Geometry) (hn : t.Near j y x) :
    fillAt (t.B.hole j) (t.viewAt y) (t.viewAt x) = t.viewAt y := by
  have near (k : Bool) (r : ℝ) (p : Tag) (h : |r| ≤ t.B.hole j p) :
      Launch (side k (t.viewAt x)) r p ↔ Launch (side k (t.viewAt y)) r p := by
    have hr : 0 < radius j := by unfold radius; positivity
    have hh := hg.2.2.1
    have h₁ : |r| ≤ t.B.h * radius j := by
      unfold Swap.Setting.hole Match.hole at h
      split at h
      · rwa [Real.coe_toNNReal _ (mul_pos hh.1 hr).le] at h
      · exact h.trans (mul_pos hh.1 hr).le
    exact (hn k r p (by nlinarith [hh.2])).symm
  have h₁ := Radii.view_regular t.M.translates t.T x
  have h₂ := Radii.view_regular t.M.translates t.T y
  exact Prod.ext (Radii.fill_same (h₁ true) (h₂ true) (near true))
    (Radii.fill_same (h₁ false) (h₂ false) (near false))

lemma diagonal (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hg : t.B.Geometry) (hn : t.Near j y x) (he : y.1 = x.1)
    (hy : Point t F G y) (hp : Pass t F v j (t.viewAt x)) (h : Answer t F v j x y) :
    t.diagonal j x y := by
  have self : t.Near j x x := fun _ _ _ _ => Iff.rfl
  have resp := h (t.viewAt x) (by rwa [unchanged hg self])
  rw [unchanged hg hn] at resp
  intro k
  simpa only [Swap.Trial.assigned,ite_true] using (apply_response op hy he resp k k).2

def Wins (t : Swap.Trial) (j : ℕ) (x y : Pairs) : Prop :=
  t.diagonal j x y ∧
    ∀ᵐ f ∂t.M.fresh, (t.patch j).fill x f ∈ t.shells j →
      let u := (t.patch j).fill y f
      ∀ k l, t.Works j (t.assigned j u k l) ∧
        Swap.Trial.Arrays (t.B.windows j) (t.original x l) (t.assigned j u k l)

lemma wins (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hg : t.B.Geometry) (hρ : t.B.ρ < 1/2) (hn : 1 ≤ (t.n : ℝ))
    (ht : AllTests t.B F v t.n) (hj : j ∈ t.indices) (hs : x ∈ t.shells j)
    (hx : Stable t F G x) (hy : Stable t F G y) (he : y.1 = x.1)
    (hnear : t.Near j y x) (h : Answer t F v j x y) : Wins t j x y := by
  have hp := admits op hρ hn ht hx.point.plain hj hs
  refine ⟨diagonal op hg hnear he hy.point hp h,?_⟩
  filter_upwards [hx.filled j,hy.filled j] with f hf hf'
  intro hsf
  have hp' := admits op hρ hn ht hf.1.plain hj hsf
  rw [hf.2] at hp'
  have resp := h (values f) hp'
  rw [← hf'.2] at resp
  exact apply_response op hf'.1 ((op.cuts (t.B.hole j) y f).2.trans he) resp

end TetrominoDeposition.Sh.SquareMatch.Build

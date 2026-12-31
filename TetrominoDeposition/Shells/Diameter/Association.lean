/-
Le Chen. Association for a thresholded comparison with the exterior fixed. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Frame
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {E V Y : Set AxisZ} {R : Region} {p : ℝ}

lemma site_finite (z w : ℝ) : (siteWindow z w).Finite := by
  refine (grid (|z| + w)).finite_toSet.subset fun i hi => grid_mem.mpr ?_
  change |(i:ℝ)-z| ≤ w at hi
  rw [abs_le] at hi ⊢
  exact ⟨by linarith [neg_le_abs z],by linarith [le_abs_self z]⟩

/-- Apply association before any selection of paths or panels.
The indicator of the union is increasing in the test rectangle.
On a successful test it agrees with the indicator of the lead. -/
lemma Data.ramp (hr : R.lo < R.hi) (hf : R.sites.Finite)
    (he : MeasurableSet E) (hy : MeasurableSet Y) (hv : MeasurableSet V)
    (hl : R.Local (fun X => X ∈ E)) (hi : R.Increasing E)
    (hu : R.Increasing (Y ∪ V)) (hp : p ≤ D.μ.real E)
    (h : ∀ X, RegularAxis X → X ∈ E → X ∈ V → X ∈ Y) :
    p * D.μ.real (V \ Y) ≤ D.μ.real (E ∩ Y) - D.μ.real E * D.μ.real Y := by
  have ha := D.clocks.association R hr hf E (Y ∪ V) he (hy.union hv) hl hi hu
  have heq : D.μ.real (E ∩ (Y ∪ V)) = D.μ.real (E ∩ Y) := by
    rw [D.transport (he.inter (hy.union hv)),D.transport (he.inter hy)]
    apply measureReal_congr
    filter_upwards [D.support] with ω hω
    constructor
    · rintro ⟨he',hy'|hv'⟩
      · exact ⟨he',hy'⟩
      · exact ⟨he',h _ hω.1 he' hv'⟩
    · exact fun ⟨e,y⟩ => ⟨e,.inl y⟩
  have hu' : D.μ.real (Y ∪ V) = D.μ.real Y + D.μ.real (V \ Y) := by
    rw [show Y ∪ V = Y ∪ (V \ Y) by ext; simp]
    exact measureReal_union (Set.disjoint_left.mpr fun _ hy' h => h.2 hy') (hv.diff hy)
  rw [heq,hu',mul_add] at ha
  exact (mul_le_mul_of_nonneg_right hp measureReal_nonneg).trans
    (le_sub_iff_add_le'.mpr ha)

end TetrominoDeposition.Shells.Diameter

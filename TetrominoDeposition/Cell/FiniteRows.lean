/-
Le Chen. Revealing independent strips from the left. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RowCylinders

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology symmDiff

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y Z : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j z : ℤ} {W : ℕ}

def finiteRows (μ : Measure Catalogue) (X : Catalogue → ℝ) :=
  MemLp X 2 μ ∧ ∃ J : Finset ℤ, seesRows J X

omit [IsProbabilityMeasure μ] in
lemma finiteRows_add (hx : finiteRows μ X) (hy : finiteRows μ Y) :
    finiteRows μ (X+Y) := by
  obtain ⟨mx,J,hJ⟩ := hx
  obtain ⟨my,K,hK⟩ := hy
  refine ⟨mx.add my,J ∪ K,?_⟩
  have h₁ : seesRows (↑(J ∪ K : Finset ℤ)) X :=
    sees_mono hJ (fun _ h => Finset.mem_union_left _ h)
  have h₂ : seesRows (↑(J ∪ K : Finset ℤ)) Y :=
    sees_mono hK (fun _ h => Finset.mem_union_right _ h)
  intro x y
  simp only [Pi.add_apply,h₁ x y,h₂ x y]

lemma cylinder_finite (μ : Measure Catalogue) [IsProbabilityMeasure μ]
    (J : Finset ℤ) {V : Set (J → FullRow)} (hV : MeasurableSet V) (c : ℝ) :
    finiteRows μ ((packRows ⁻¹' cylinder J V).indicator fun _ => c) := by
  refine ⟨(memLp_const c).indicator (packRows_meas (hV.cylinder J)).nullMeasurableSet,J,?_⟩
  intro x y
  have he : J.restrict (packRows (takeRows J x y)) = J.restrict (packRows x) := by
    funext z
    simp [Finset.restrict,packRows,wholeRow,takeRows,z.property]
  have h : takeRows J x y ∈ packRows ⁻¹' cylinder J V ↔ x ∈ packRows ⁻¹' cylinder J V := by
    rw [Set.mem_preimage,Set.mem_preimage,mem_cylinder,mem_cylinder,he]
  by_cases hx : x ∈ packRows ⁻¹' cylinder J V
  · rw [indicator_of_mem (h.mpr hx),indicator_of_mem hx]
  rw [indicator_of_notMem (mt h.mp hx),indicator_of_notMem hx]

end Chord

end TetrominoDeposition.Cell

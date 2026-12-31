/-
Le Chen. Restricting the covariance to the retained strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RetainedProjection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {V G Y : Catalogue → ℝ} {B : ℝ} {S A C : Set ℤ} {i : ℤ} {W K : ℕ}

lemma retained_tel (μ : Measure Catalogue) (V : Catalogue → ℝ) (W K : ℕ) :
    (fun x => ∑ i ∈ shifts K, stripDiff μ W V i x) =
      rowBand μ (throughStrip W K) (throughStrip W (-(K:ℤ)-1)) V := by
  funext x
  exact row_telescope K (fun i => rowMean μ (throughStrip W i) V x)

lemma retained_sum (hi : iIndepFun wholeRow μ) (W K : ℕ)
    (hv : Measurable V) (hb : ∀ᵐ x ∂μ, |V x| ≤ 2*B) (hg : MemLp G 2 μ) :
    (∑ i ∈ shifts K, pairing μ G (stripDiff μ W V i)) =
      pairing μ G (rowBand μ (throughStrip W K) (throughStrip W (-(K:ℤ)-1)) V) := by
  rw [← retained_tel]
  simp only [pairing,Finset.mul_sum]
  symm
  exact integral_finsetSum _ fun i _ => hg.integrable_mul
    (row_mem (stripDiff_meas μ W hv i) (stripDiff_bound hi W hb i))

end Chord

end TetrominoDeposition.Cell

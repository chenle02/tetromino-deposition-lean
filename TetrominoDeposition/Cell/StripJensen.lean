/-
Le Chen. Square bounds for the translated strip differences. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCovariance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y K : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j : ℤ} {W L : ℕ}

lemma shift_jensen (L : ℕ) (f : ℤ → ℝ) :
    ((∑ j ∈ shifts L, f j) / ((shifts L).card:ℝ))^2 ≤
      (∑ j ∈ shifts L, f j ^ 2) / ((shifts L).card:ℝ) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (shifts L) (fun _ => (1:ℝ)) f
  rw [div_pow,pow_two ((shifts L).card:ℝ),div_le_div_iff₀ (mul_pos (shifts_pos L) (shifts_pos L)) (shifts_pos L)]
  simpa [pow_two,mul_comm,mul_left_comm,mul_assoc] using
    mul_le_mul_of_nonneg_right h (shifts_pos L).le

lemma stripAverage_sq (hs : StripInvariant μ W) (L : ℕ)
    (hx : Measurable X) (hb : ∀ᵐ x ∂μ, |X x| ≤ B) :
    (∫ x, stripAverage W L X x ^ 2 ∂μ) ≤ ∫ x, X x ^ 2 ∂μ := by
  have hv := row_mem (stripAverage_meas W L hx) (stripAverage_bound hs L hb)
  have hu := (row_mem hx hb).integrable_sq
  refine le_trans ?_ (le_of_eq (stripAverage_integral hs L hu))
  have hn : Integrable (stripAverage W L (fun x => X x ^ 2)) μ :=
    (integrable_finsetSum _ (fun j _ => (hs j).integrable_comp_of_integrable hu)).div_const _
  exact integral_mono hv.integrable_sq hn fun x => shift_jensen L fun j => X (byStrips W j x)

end Chord

end TetrominoDeposition.Cell

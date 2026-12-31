/-
Le Chen. Normalize by a fixed multiple of the envelope and spend half the mean loss. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapBoxExpMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a B K c r : ℝ}

lemma box_exp_mean {f : Ω → ℝ} (hf : Integrable f P) (hB : 0 < B) (hK : 0 < K)
    (hm : (∫ ω, f ω ∂P) ≤ a - c*B) :
    (∫ ω, (f ω-a)/(K*B) ∂P) ≤ -(c/K) := by
  rw [integral_div,integral_sub hf (integrable_const _),integral_const,probReal_univ,
    one_smul,div_le_iff₀ (mul_pos hK hB),neg_mul,← mul_assoc,div_mul_cancel₀ _ hK.ne']
  linarith only [hm]

lemma box_exp_test (hB : 0 < B) (hK : 0 < K) (hr : 0 < r) {n : ℕ} (f : ℕ → ℝ)
    (hm : (n:ℝ)*(a - c/2*B) ≤ ∑ j ∈ Finset.range n, f j) :
    0 ≤ ∑ j ∈ Finset.range n, r*((f j-a)/(K*B)+(c/K)/2) := by
  have he (j : ℕ) : r*((f j-a)/(K*B)+(c/K)/2) = (r/(K*B))*(f j-(a-c/2*B)) := by
    field_simp
    ring
  simp_rw [he]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hm)

end TetrominoDeposition.Ages.Diagram

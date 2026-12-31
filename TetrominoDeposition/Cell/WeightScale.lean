/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.WeightIntegral

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

lemma choose_price {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (v : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ baseCost δ θ (v+η) < Real.exp (θ*(v+2*η)) := by
  let L := intervalPrice δ depthCut
  have hp : 0 < L := intervalPrice_pos hδ depthCut_pos.le
  let θ := L / η
  refine ⟨θ,div_pos hp hη,?_⟩
  have hθ : θ*η = L := div_mul_cancel₀ L hη.ne'
  have e : θ*(v+2*η) = L + θ*(v+η) := by linarith
  rw [e,Real.exp_add]
  exact mul_lt_mul_of_pos_right (show L < Real.exp L by linarith [Real.add_one_le_exp L])
    (Real.exp_pos _)

lemma block_dimensions {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ᶠ T : ℕ in atTop,
      0 < T ∧ 0 < ⌊δ*T⌋₊ ∧ δ*T/2 ≤ (⌊δ*T⌋₊ : ℝ) ∧ ⌊δ*T⌋₊ ≤ T := by
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2/δ))] with T ht he
  have ht' : (0:ℝ) < T := by positivity
  have h : 2 ≤ δ*T := (div_le_iff₀' hδ).mp he
  have hl : δ*T/2 ≤ (⌊δ*T⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (δ*T)]
  have hu := (width_le hδ.le T).trans (mul_le_of_le_one_left ht'.le hδ'.le)
  exact ⟨ht,Nat.cast_pos.mp (show (0:ℝ) < ⌊δ*T⌋₊ by linarith),hl,Nat.cast_le.mp hu⟩

end TetrominoDeposition.Cell

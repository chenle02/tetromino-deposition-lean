/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.ScaleTrackingTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {H K ζ C a w s t x y r T R δ ε τ : ℝ} {P : TailParameters}

lemma high_power (hH : 204000 ≤ H) {j : ℕ} (hj : 1 ≤ j) : 204000 ≤ H^j := by
  exact hH.trans (by simpa using
    (pow_le_pow_right₀ (by linarith : 1 ≤ H) hj : H^1 ≤ H^j))

lemma delta_small (hH : 204000 ≤ H) :
    (powers H K ζ).δ ≤ 1/10000 := by
  have hp : 0 < H := by linarith
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [high_power hH (j:=4) (by decide)])

lemma exponent_room (hH : 204000 ≤ H) :
    (powers H K ζ).δ + (powers H K ζ).ε ≤ (powers H K ζ).τ := by
  have hp : 0 < H := by linarith
  simp only [powers]
  field_simp
  linarith

lemma rho_exponent (hH : 204000 ≤ H) :
    -(1:ℝ)/2000 ≤ -2*(powers H K ζ).δ/(powers H K ζ).τ := by
  have hp : 0 < H := by linarith
  simp only [powers]
  field_simp
  linarith

lemma powers_valid (hH : 204000 ≤ H) (hK : 1 ≤ K) (hz : 0 < ζ) (hz' : ζ ≤ 1) :
    (powers H K ζ).Valid := by
  have hp : 0 < H := by linarith
  have hd := delta_small (K:=K) (ζ:=ζ) hH
  refine ⟨hK,hz,hz',?_,?_,?_,?_⟩
  all_goals simp only [powers] at *
  · positivity
  · positivity
  · positivity
  · linarith

lemma moment_large (hH : 204000 ≤ H) :
    8 ≤ momentOrder H ∧ 1 < (powers H K ζ).ε*momentOrder H := by
  have hp : 0 < H := by linarith
  have hh := high_power hH (j:=6) (by decide)
  simp only [powers,momentOrder]
  constructor
  · linarith [high_power hH (j:=10) (by decide)]
  field_simp
  linarith

end Chord

end TetrominoDeposition.Cell

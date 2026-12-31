/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.ParameterRoom

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {H K ζ C a w s t x y r T R δ ε τ : ℝ} {P : TailParameters}

lemma period_form (H : ℝ) :
    periodRatio H = (2:ℝ)^(H*(2000*(100*H+2))) :=
  (Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) H _).symm

lemma period_large (hH : 204000 ≤ H) : 2 ≤ periodRatio H := by
  rw [period_form]
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ H*(2000*(100*H+2)) by nlinarith)

lemma period_small_power (hH : 204000 ≤ H) (hc : 0 ≤ C) (h : 204000*C ≤ H) :
    (periodRatio H)^(C*(powers H K ζ).τ) ≤ 2 := by
  have hp : 0 < H := by linarith
  rw [period_form,← Real.rpow_mul (by norm_num)]
  have he : H*(2000*(100*H+2))*(C*(1/H^3)) ≤ 1 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h hp.le,
      mul_le_mul_of_nonneg_left (show 1 ≤ H by linarith) hc]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he).trans_eq
    (Real.rpow_one _)

end Chord

open Chord

theorem parameterBounds : ParameterBounds := by
  intro H K ζ hH hK hz hz' P R
  have hm := moment_large (K:=K) (ζ:=ζ) hH
  exact ⟨powers_valid hH hK hz hz',period_large hH,hm.1,hm.2,
    fun _ hc h => period_small_power hH hc h⟩

end TetrominoDeposition.Cell

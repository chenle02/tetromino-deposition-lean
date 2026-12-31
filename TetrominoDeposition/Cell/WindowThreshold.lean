/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.WindowScale
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {v ε β d δ u : ℝ} {T m j : ℕ}

lemma width_threshold (hv : 0 ≤ v) (hβ : 0 < β) (hδ : 0 < δ)
    (he : (v+β)*(1+β) + |u| * δ < v+ε) (hj : j < ⌊δ*T⌋₊) :
    (v+β)*((T : ℝ) + ⌊β*T⌋₊) + |u| * j ≤ (v+ε)*T := by
  have h₁ := mul_le_mul_of_nonneg_left (total_le hβ T) (add_nonneg hv hβ.le)
  have hj' := (show (j : ℝ) ≤ ⌊δ*T⌋₊ by exact_mod_cast hj.le).trans (width_le hδ.le T)
  have h₂ := mul_le_mul_of_nonneg_left hj' (abs_nonneg u)
  refine (add_le_add h₁ h₂).trans ?_
  rw [← mul_assoc,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg _)

lemma ratio_high {p r : ℝ} (hv : 0 ≤ v) (hβ : 0 < β) (hδ : 0 < δ)
    (he : (v+β)*(1+β) + |u| * δ < v+ε) (hj : j < ⌊δ*T⌋₊)
    (ht : 0 < T) (hp : (v+ε)*T < p) (hr : p - |u| * j ≤ r) :
    v+β < r / (((T : Time) + (⌊β*T⌋₊ : ℕ) : Time) : ℝ) := by
  rw [NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_natCast,lt_div_iff₀ (by positivity)]
  exact (le_sub_iff_add_le.mpr (width_threshold hv hβ hδ he hj)).trans_lt
    (by linarith)

end TetrominoDeposition.Cell

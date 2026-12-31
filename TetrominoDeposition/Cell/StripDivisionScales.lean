/-
Le Chen. Scale comparisons and the size of the retained set. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripDivisionTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripDivision

variable {A R π S B C D : ℝ}

lemma scale {H : ℝ} (h : 0 ≤ H) : 1 ≤ base H ∧ base H ≤ periodRatio H := by
  have ha : 1 ≤ base H := Real.one_le_rpow (by norm_num) h
  refine ⟨ha,?_⟩
  calc
    base H = base H ^ (1:ℝ) := (Real.rpow_one _).symm
    _ ≤ periodRatio H := Real.rpow_le_rpow_of_exponent_le ha
      (by unfold divisions; linarith)

lemma triples {j n K : ℕ} (hr : 1 ≤ R) (hn : (j:ℝ)*n ≤ R) (hk : (K:ℝ) ≤ R^10) :
    (j:ℝ)*n*(2*(K:ℝ)+1) ≤ 3*R^12 := by
  have h : 1 ≤ R^10 := one_le_pow₀ hr
  calc
    _ ≤ R*(3*R^10) := mul_le_mul hn (by linarith) (by positivity) (by positivity)
    _ = 3*R^11 := by ring
    _ ≤ _ := by gcongr; norm_num

lemma cap {j n : ℕ} (hr : (j:ℝ)*n*B^2 ≤ 4*S^2) :
    (j:ℝ)*n*(A^2*B)^2 ≤ 4*A^4*S^2 := by
  convert mul_le_mul_of_nonneg_left hr (show 0 ≤ A^4 by positivity) using 1 <;> ring

lemma decay (ha : 1 ≤ A) (hr : A ≤ R) {x : ℝ} (hx : x ≤ -10) :
    R^x ≤ A^(-(10:ℝ)) := by
  refine (Real.rpow_le_rpow_of_exponent_le (ha.trans hr) hx).trans ?_
  exact Real.rpow_le_rpow_of_nonpos (by linarith) hr (by norm_num)

lemma power_mul (hr : 1 ≤ R) :
    R * R^(-(4000:ℝ)) = R^(-(3999:ℝ)) := by
  rw [show -(3999:ℝ) = 1 + -(4000:ℝ) by norm_num,Real.rpow_add (by linarith : 0 < R),
    Real.rpow_one]

end StripDivision

end TetrominoDeposition.Cell

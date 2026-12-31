/-
Le Chen. Centred exponential moments and tails at a fixed sticky fraction. Book, Chapters 4
and 14. Time and tilt are physical throughout.
-/
module

public import TetrominoDeposition.Cell.ConcentrationTarget
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- A time interval of length at most the reciprocal of this rate
keeps the change from support level n to n+1 bounded. -/
def supportRate : ℝ := 1 + 8 * Real.exp 2

lemma supportRate_pos : 0 < supportRate := by unfold supportRate; positivity

def fence (ε x n s t : ℝ) :=
  ε * n^2 * Real.exp (x + (t-s) * supportRate * n)

variable {ε x y n s t : ℝ}

lemma fence_pos (he : 0 < ε) (hn : 0 < n) (x s t : ℝ) :
    0 < fence ε x n s t := by unfold fence; positivity

lemma fence_deriv (ε x n s t : ℝ) :
    HasDerivAt (fence ε x n s) (supportRate * n * fence ε x n s t) t := by
  have h := ((((hasDerivAt_id' t).sub_const s).mul_const supportRate).mul_const n).const_add x
  have e := h.exp.const_mul (ε * n^2)
  convert e using 1 <;> unfold fence <;> ring

lemma fence_step (he : 0 < ε) (hn : 1 ≤ n) (hy : y ≤ x + 1)
    (ht : (t-s)*supportRate ≤ 1) :
    fence ε y (n+1) s t ≤ 4 * Real.exp 2 * fence ε x n s t := by
  have h₁ : (n+1)^2 ≤ 4 * n^2 := by nlinarith
  have h₂ : y+(t-s)*supportRate*(n+1) ≤ 2 + (x+(t-s)*supportRate*n) := by linarith
  unfold fence
  calc
    _ ≤ ε * (4 * n^2) * Real.exp (2 + (x+(t-s)*supportRate*n)) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

lemma fence_large (he : 0 < ε) (hn : 1 ≤ n) {C k : ℝ} (hc : 0 ≤ C)
    (hk : k ≤ 2 * n) (h : 2 * C ≤ n * ε) (x : ℝ) (ht : s ≤ t) :
    k * C * Real.exp x ≤ fence ε x n s t := by
  have hh : 0 ≤ (t-s) * supportRate * n :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) supportRate_pos.le) (by linarith)
  have he' : k*C ≤ ε*n^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hk hc, mul_le_mul_of_nonneg_left h
      (show 0 ≤ n by linarith)]
  unfold fence
  gcongr
  linarith

end TetrominoDeposition.Cell

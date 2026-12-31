/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.GridGainTarget
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {n : Counts} {s t T : Time} {j : ℤ} {r k : ℕ}

def pairScale (M : ℝ) := (M+2) / Real.exp (-2)

def pairBudget (M t : ℝ) := ⌈pairScale M * Real.log (2+t)⌉₊

lemma slice_log {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.log (2+x) := by
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_three])

lemma control_numbers {x M : ℝ} (hx : 2 ≤ x) (hm : 0 < M) :
    1 ≤ pairBudget M x ∧
    (pairBudget M x : ℝ) ≤ (pairScale M + 1) * Real.log (2+x) ∧
    Real.exp (-Real.exp (-2) * pairBudget M x) ≤ x^(-M) / x^2 := by
  have hp : 0 < x := by linarith
  have hl := slice_log hx
  have hq : 0 < pairScale M * Real.log (2+x) :=
    mul_pos (by unfold pairScale; positivity) (by linarith)
  refine ⟨Nat.ceil_pos.mpr hq,?_,?_⟩
  · have hc := Nat.ceil_lt_add_one hq.le
    unfold pairBudget
    linarith
  · have he := Nat.le_ceil (pairScale M * Real.log (2+x))
    have hg : (M+2) * Real.log x ≤ Real.exp (-2) * pairBudget M x := by
      refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hp (by linarith :
        x ≤ 2+x)) (by positivity : 0 ≤ M+2)) ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
      rw [pairScale,← mul_assoc,mul_div_cancel₀ _ (Real.exp_pos _).ne']
    rw [Real.rpow_def_of_pos hp,le_div_iff₀ (by positivity : 0 < x^2)]
    calc
      _ = Real.exp (-Real.exp (-2) * pairBudget M x + (2:ℕ) * Real.log x) := by
        rw [Real.exp_add,Real.exp_natCast_mul,Real.exp_log hp]
      _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; linarith)

end Competition

end TetrominoDeposition.Cell

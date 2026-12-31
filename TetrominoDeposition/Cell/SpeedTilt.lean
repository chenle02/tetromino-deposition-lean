/-
Le Chen. The common speed on the line, its mean formula and its response to tilt. Book,
Chapter 4.
-/
module

public import TetrominoDeposition.Cell.RatioLimit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v ε : ℝ} {z : ℤ} {t : Time}

lemma expected_tilt (h : Inputs μ P N B) (side : EndFixed) (u v : ℝ) (m : ℕ) :
    expectedRatio P N B side u m - expectedRatio P N B side v m ≤
      96 * Real.exp 1 * |u-v| := by
  let t : Time := (m+1 : ℕ)
  have hi := fromZero_int h side u 0 t
  have hj := fromZero_int h side v 0 t
  have he := lineScore_difference h 0 (initialWindow t) side u v
  simp only [initialWindow,NNReal.coe_zero,sub_zero,t,NNReal.coe_natCast] at he
  have hu := abs_integral_le_integral_abs (μ:=P)
    (f:=fun ω => scoreFromZero N B side u 0 t ω - scoreFromZero N B side v 0 t ω)
  rw [integral_sub hi hj] at hu
  unfold expectedRatio
  rw [← sub_div,div_le_iff₀ (show (0:ℝ) < (m+1:ℕ) by positivity)]
  exact (le_abs_self _).trans (hu.trans he)

lemma speed_tilt (h : Inputs μ P N B) (side : EndFixed) (u v : ℝ) :
    |lineSpeed P N B side u - lineSpeed P N B side v| ≤ 96 * Real.exp 1 * |u-v| := by
  have e (x y : ℝ) :
      lineSpeed P N B side x ≤ lineSpeed P N B side y + 96 * Real.exp 1 * |x-y| := by
    refine csSup_le (range_nonempty (expectedRatio P N B side x)) ?_
    rintro _ ⟨m,rfl⟩
    change expectedRatio P N B side x m ≤ _
    linarith [expected_tilt h side x y m,ratio_le_speed h side y m]
  rw [abs_le]
  have he := e v u
  rw [abs_sub_comm] at he
  constructor <;> linarith [e u v]

end TetrominoDeposition.Cell

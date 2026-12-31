/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.BlockDeviation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

variable {u : ℝ} {side : EndFixed} {z : ℤ} {t T : Time}

lemma ratio_integrable (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) (z : ℤ) (t : Time) :
    Integrable (fun ω => scoreFromZero N B side u z t ω / (t : ℝ)) P :=
  (fromZero_int h side u z t).div_const _

lemma mean_next (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) (z : ℤ) (t : Time) :
    (∫ ω, scoreFromZero N B side u z t ω ∂P) ≤
      lineSpeed P N B side u * ((t : ℝ) + 1) := by
  let m := ⌊(t : ℝ)⌋₊
  let T : Time := (m+1 : ℕ)
  have ht : t ≤ T := by
    rw [← NNReal.coe_le_coe]
    simp only [T,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hm := integral_mono_ae (fromZero_int h side u z t) (fromZero_int h side u z T)
    ((fromZero_mono h side u z).mono fun _ he => he ht)
  rw [(same_score h side u T z).integral_eq] at hm
  have hi := (div_le_iff₀ (show 0 < ((m+1 : ℕ) : ℝ) by positivity)).mp
    (ratio_le_speed h side u m)
  refine (hm.trans hi).trans (mul_le_mul_of_nonneg_left ?_
    (zero_le_one.trans (speed_bounds h side u).1))
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (Nat.floor_le t.coe_nonneg) _

lemma mean_ratio_le (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) (z : ℤ)
    (ht : 0 < t) :
    (∫ ω, scoreFromZero N B side u z t ω / (t : ℝ) ∂P) ≤
      lineSpeed P N B side u + lineSpeed P N B side u / (t : ℝ) := by
  rw [integral_div]
  refine (div_le_div_of_nonneg_right (mean_next h side u z t) t.coe_nonneg).trans_eq ?_
  rw [mul_add,mul_one,add_div,mul_div_cancel_right₀ _ (show (t : ℝ) ≠ 0 from (show (0 : ℝ) < t from ht).ne')]

end TetrominoDeposition.Cell

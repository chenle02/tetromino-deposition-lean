/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.ParentProduct

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {T t s d l : Time} {i j : ℕ} {k : ℤ} {b : Bool}
  {v B : ℝ → ℝ} {F G U V : Ω → ℝ} {E : Set Ω}
  {a w h X e c D q r g m z x y p ε δ Z A C L R S W π Y : ℝ}

lemma parent_power (hA : 1 ≤ A) (hY : 0 < Y) (hW : 0 < W)
    (he : (j:ℝ)*Y*W*A^600 ≤ 4*S^2) :
    (j:ℝ)*Y*W*A^3 ≤ 4*A^(-(590:ℝ))*S^2 := by
  have ha := zero_lt_one.trans_le hA
  have h : (j:ℝ)*Y*W*A^3*A^590 ≤ 4*S^2 := by
    rw [mul_assoc _ (A^3),← pow_add]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by decide : 3+590 ≤ (600:ℕ)))
      (by positivity)).trans he
  rw [Real.rpow_neg ha.le,show (590:ℝ) = ↑(590:ℕ) by norm_num,Real.rpow_natCast,
    mul_right_comm 4,← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr h

lemma parent_spill (hA : 1 ≤ A) (hR : A ≤ R) (hj : (j:ℝ) ≤ R) :
    (j:ℝ)*R^(-(8000:ℝ)) ≤ A^(-(590:ℝ)) := by
  have hp := zero_lt_one.trans_le (hA.trans hR)
  refine (mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg hp.le _)).trans ?_
  calc
    _ = R^((1:ℝ)+ -8000) := by rw [Real.rpow_add hp,Real.rpow_one]
    _ ≤ R^(-(590:ℝ)) := Real.rpow_le_rpow_of_exponent_le (hA.trans hR) (by norm_num)
    _ ≤ _ := by
      rw [Real.rpow_neg hp.le,Real.rpow_neg (zero_le_one.trans hA)]
      have ha := zero_lt_one.trans_le hA
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow ha.le hR (by norm_num))

end Chord

end TetrominoDeposition.Cell

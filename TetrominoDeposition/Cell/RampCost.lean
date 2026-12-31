/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RampCaps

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

def rampCost (D : ℝ) := 500*(D+1)*Real.exp 8

lemma ramp_exp : 1 ≤ Real.exp 8 := Real.one_le_exp_iff.mpr (by norm_num)

lemma ramp_cost (hd : 1 ≤ D) :
    48 ≤ rampCost D ∧ 2*Real.exp 8+48 ≤ rampCost D ∧ 12*Real.exp 8 ≤ rampCost D ∧
      4*(2*(3*Real.exp 8*D+75))+48 ≤ rampCost D := by
  have he := ramp_exp
  have h₁ := le_mul_of_one_le_left (Real.exp_pos 8).le hd
  unfold rampCost
  constructor
  · linarith
  refine ⟨by linarith,by linarith,by linarith⟩

lemma tiny_damp (hR : 1 ≤ R) (hS : 0 < S) (hZ : S ≤ R*Z) :
    R^(-(8000:ℝ))*S ≤ Z ∧ R^(-(8000:ℝ))*S^2 ≤ Z^2 := by
  have hr := zero_lt_one.trans_le hR
  have he : R^(-(8000:ℝ)) ≤ R⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have he' : R^(-(8000:ℝ)) ≤ (R^2)⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_neg hr.le]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  refine ⟨(mul_le_mul_of_nonneg_right he hS.le).trans ((inv_mul_le_iff₀ hr).mpr hZ),
    (mul_le_mul_of_nonneg_right he' (sq_nonneg S)).trans ?_⟩
  rw [inv_mul_le_iff₀ (by positivity),← mul_pow]
  exact pow_le_pow_left₀ hS.le hZ _

end Chord

end TetrominoDeposition.Cell

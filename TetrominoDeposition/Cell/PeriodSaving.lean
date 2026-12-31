/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.ShortStrip
public import TetrominoDeposition.Cell.ScaleTrackingClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

lemma base_multiple (hX : 2040000 ≤ X) :
    40000000 ≤ (2:ℝ)^(X/2) ∧ 40000000 ≤ base X ∧
      1000*(4096*base X) ≤ periodRatio X := by
  have h₁ : 40000000 ≤ (2:ℝ)^(X/2) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : (26:ℝ) ≤ X/2))
    norm_num
  have h₂ := h₁.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : X/2 ≤ X))
  refine ⟨h₁,h₂,?_⟩
  have ha : 40000000 ≤ base X := h₂
  have h₃ : base X^((2:ℝ)) ≤ periodRatio X :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [ha] : 1 ≤ base X)
      (by unfold divisions; linarith : (2:ℝ) ≤ 2000*(divisions X+2))
  rw [Real.rpow_two] at h₃
  linarith only [h₃,mul_le_mul_of_nonneg_right ha
    (by linarith only [ha] : 0 ≤ base X),ha]

lemma period_exponent (hX : 2040000 ≤ X) :
    X*(2000*(100*X+2))*12032 ≤ X/2*momentOrder X := by
  have h₁ := pow_le_pow_right₀ (by linarith : 1 ≤ X) (by decide : (3:ℕ) ≤ 10)
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2040000) hX 2
  have h₃ := mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ X)
  have h₄ : (2000*(100*X+2))*12032 ≤ momentOrder X/2 := by
    unfold momentOrder
    linarith only [hX,h₁,h₃]
  linarith only [mul_le_mul_of_nonneg_left h₄ (by linarith : 0 ≤ X)]

lemma period_saving (hX : 2040000 ≤ X) :
    (40000000/base X)^(momentOrder X) ≤ (periodRatio X)^(-(12032:ℝ)) := by
  have h₁ : 40000000/base X ≤ (2:ℝ)^(-(X/2)) := by
    rw [div_le_iff₀ (by unfold base; positivity : 0 < base X),base,
      ← Real.rpow_add (by norm_num),show -(X/2)+X = X/2 by ring]
    exact (base_multiple hX).1
  have h₂ : 0 ≤ momentOrder X := by unfold momentOrder; positivity
  refine (Real.rpow_le_rpow (by unfold base; positivity) h₁ h₂).trans ?_
  rw [period_form,← Real.rpow_mul (by norm_num),← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith only [period_exponent hX])

end Chord

end TetrominoDeposition.Cell

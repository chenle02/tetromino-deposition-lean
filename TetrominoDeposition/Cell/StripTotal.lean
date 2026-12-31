/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.StripTail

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

variable {J W η ρ z₀ : ℝ}

lemma strip_count (hη : 0 < η) (hη' : η ≤ 1) (hR : 1 ≤ R)
    (hW : 0 < W) (hJ : J ≤ R^9*W) (hd : η*W ≤ D) :
    (J/D+1)*η ≤ 2*R^9 := by
  have hd' := (mul_pos hη hW).trans_le hd
  have h₁ : J/D*η ≤ R^9 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hd']
    linarith only [mul_le_mul_of_nonneg_right hJ hη.le,
      mul_le_mul_of_nonneg_left hd (show 0 ≤ R^9 by positivity)]
  have h₂ : 1 ≤ R^9 := one_le_pow₀ hR
  linarith only [h₁,h₂,hη']

lemma strip_total (hη : 0 < η) (hη' : η ≤ 1) (hR : 10000 ≤ R)
    (hr : 0 < r) (hW : 0 < W) (hJ : J ≤ R^9*W) (hd : η*W ≤ D) (q ρ : ℝ) :
    (J/D+1)*(2*(R^(-(12032:ℝ))*r^(-q)*η*ρ^2)) ≤ stripBudget R r q*ρ^2 := by
  have hr' : 1 ≤ R := by linarith
  have hp := zero_lt_one.trans_le hr'
  have hc := strip_count hη hη' hr' hW hJ hd
  have h₁ : (J/D+1)*2*η ≤ R^12 := by
    have h₂ : 4 ≤ R^3 := (by linarith : 4 ≤ R).trans
      (by simpa using (pow_le_pow_right₀ hr' (by decide : (1:ℕ) ≤ 3)))
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ R^9 by positivity)
    linarith only [h₃,hc]
  have h₂ : R^12*R^(-(12032:ℝ)) = R^(-(12020:ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hp]
    norm_num
  have h₃ := mul_le_mul_of_nonneg_right h₁
    (by positivity : 0 ≤ R^(-(12032:ℝ))*r^(-q)*ρ^2)
  unfold stripBudget
  rw [← h₂]
  linarith only [h₃]

end Chord

end TetrominoDeposition.Cell

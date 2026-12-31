/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RatioPowers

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

lemma long_strip_tail (ho : RangeOrder H q R A) (ht : 1 ≤ T)
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hη : 0 < η) (hη' : η ≤ 1)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (he : 0 < e) (he' : p*e ≤ tp T 510)
    (hb : 1 ≤ B) (hu : 10000000*(B/(p*e)) ≤ stripRatio H A r η ρ p) :
    ((10000000*(B/(p*e)))^q+T^(-5*q))*p^2 ≤
      2*(R^(-(12032:ℝ))*r^(-q)*η*ρ^2) := by
  have hp' := zero_lt_one.trans_le hp
  have ht' := zero_lt_one.trans_le ht
  have hq : 0 ≤ q := by linarith only [ho.moment]
  have hB := zero_lt_one.trans_le hb
  have h₁ : p*e ≤ T := he'.trans ((Real.rpow_le_rpow_of_exponent_le ht
    (by norm_num : (510:ℝ)/1000 ≤ 1)).trans_eq (Real.rpow_one T))
  have h₂ : T⁻¹ ≤ 10000000*(B/(p*e)) := by
    rw [← one_div]
    exact (div_le_div₀ hB.le hb (by positivity) h₁).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have h₃ := Real.rpow_le_rpow (by positivity) h₂ hq
  rw [Real.inv_rpow ht'.le,← Real.rpow_neg ht'.le] at h₃
  have h₄ := (Real.rpow_le_rpow_of_exponent_le ht (by linarith : -5*q ≤ -q)).trans h₃
  have h₅ := Real.rpow_le_rpow (by positivity) hu hq
  have h₆ := (mul_le_mul_of_nonneg_right h₅ (sq_nonneg p)).trans
    (strip_power_bound ho hη hη' hρ hρ' hp hr)
  linarith only [h₆,mul_le_mul_of_nonneg_right h₄ (sq_nonneg p)]

end Chord

end TetrominoDeposition.Cell

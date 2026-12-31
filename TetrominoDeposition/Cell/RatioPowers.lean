/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.StripRatio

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

lemma strip_powers (ho : RangeOrder H q R A) (hη : 0 < η) (hη' : η ≤ 1)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hp : 1 ≤ p) :
    (η^H.ε)^q ≤ η ∧ (ρ^((1:ℝ)/4-H.δ))^q ≤ ρ^2 ∧
    (p^(H.ε-1))^q*p^2 ≤ 1 := by
  have hp' := zero_lt_one.trans_le hp
  have hd : 1/8 ≤ 1/4-H.δ := by
    have h := ho.piece
    unfold piecePower at h
    linarith only [h,ho.valid.hτ]
  have he : H.ε-1 ≤ -1/2 := by linarith only [ho.valid.room,ho.valid.hδ]
  have hq : 0 ≤ q := by linarith only [ho.moment]
  rw [← Real.rpow_mul hη.le,← Real.rpow_mul hρ.le,← Real.rpow_mul hp'.le,
    ← Real.rpow_two ρ,← Real.rpow_two p,← Real.rpow_add hp']
  refine ⟨?_,Real.rpow_le_rpow_of_exponent_ge hρ hρ' ?_,?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_ge hη hη' ho.enough).trans_eq (Real.rpow_one _)
  · linarith only [ho.moment,mul_le_mul_of_nonneg_right hd hq]
  exact (Real.rpow_le_rpow_of_exponent_le hp
    (by linarith only [ho.moment,mul_le_mul_of_nonneg_right he hq] :
      (H.ε-1)*q+2 ≤ 0)).trans_eq (Real.rpow_zero _)

lemma strip_power_bound (ho : RangeOrder H q R A) (hη : 0 < η) (hη' : η ≤ 1)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hp : 1 ≤ p) (hr : 1 ≤ r) :
    (stripRatio H A r η ρ p)^q*p^2 ≤ R^(-(12032:ℝ))*r^(-q)*η*ρ^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := strip_powers ho hη hη' hρ hρ' hp
  have hp' := zero_lt_one.trans_le hp
  have ha := zero_lt_one.trans_le ho.big
  have hR := zero_lt_one.trans_le ho.period
  have hr' := zero_lt_one.trans_le hr
  unfold stripRatio
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    Real.inv_rpow hr'.le,← Real.rpow_neg hr'.le,mul_assoc _ ((p^(H.ε-1))^q)]
  refine (mul_le_of_le_one_right (by positivity) h₃).trans ?_
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right ho.saving (by positivity)) h₁
    (by positivity) (by positivity)) h₂ (by positivity) (by positivity)

end Chord

end TetrominoDeposition.Cell

/-
Le Chen. A05 AgeInputSupply proof from NoiseSupply (noiseSupply), gradientMoment,
ageContraction and the hypothesis SpeedInput on [-4a,4a]. Target untouched.
-/
module

public import TetrominoDeposition.Ages.AgeInputSupplyTarget
public import TetrominoDeposition.Ages.NoiseProof
public import TetrominoDeposition.Speed.GradientMoment
public import TetrominoDeposition.Speed.AgeContraction

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ages

open Graphical

universe v

theorem ageInputSupply : AgeInputSupply.{v} := by
  intro α _hα a ha γ _hγ C₀ hC₀ htest hspd
  obtain ⟨J, hJ, hNoise⟩ := noiseSupply α htest.1
  have hC_left : C₀ ≤ max C₀ (4 * C₀ + 6 * a) := le_max_left _ _
  have hC_right : 4 * C₀ + 6 * a ≤ max C₀ (4 * C₀ + 6 * a) := le_max_right _ _
  have hCpos : 0 < max C₀ (4 * C₀ + 6 * a) := lt_of_lt_of_le hC₀ hC_left
  refine And.intro htest (Exists.intro (max C₀ (4 * C₀ + 6 * a))
    (Exists.intro J (And.intro hCpos (And.intro hJ ?_))))
  intro Ω _instMS X hx
  have hNoiseX : X.NoiseInput J := hNoise Ω X hx
  have hsX := hspd Ω X hx
  obtain ⟨hconv, hstrict, heven, hlip, hs0, hderiv⟩ := hsX
  have hderiv' : ∀ u : ℝ, |u| ≤ 4 * a →
      DifferentiableAt ℝ X.speed u ∧
        ∀ v : ℝ, |v| ≤ 4 * a → |deriv X.speed u - deriv X.speed v| ≤
          max C₀ (4 * C₀ + 6 * a) * |u - v| ^ γ := by
    intro u hu
    obtain ⟨hd, hv⟩ := hderiv u hu
    refine ⟨hd, fun v hv' => ?_⟩
    exact le_trans (hv v hv')
      (mul_le_mul_of_nonneg_right hC_left (Real.rpow_nonneg (abs_nonneg _) γ))
  have hSpeedX : X.SpeedInput a γ (max C₀ (4 * C₀ + 6 * a)) :=
    And.intro hconv (And.intro hstrict (And.intro heven
      (And.intro hlip (And.intro (le_trans hs0 hC_left) hderiv'))))
  have hGradX : X.GradientInput a (max C₀ (4 * C₀ + 6 * a)) := by
    intro u hu
    refine And.intro ?_ ?_
    · intro t ht
      have hgm := TetrominoDeposition.Speed.gradientMoment Ω X u t ht
      have hbound : 4 * X.speed u + 2 * |u| ≤ max C₀ (4 * C₀ + 6 * a) := by
        have hl := abs_le.mp (hlip u 0)
        simp only [sub_zero] at hl
        linarith [hl.2, hC_right]
      exact And.intro hgm.1 (le_trans hgm.2 hbound)
    · intro T hT t hTt s hs
      exact (TetrominoDeposition.Speed.ageContraction Ω X u T t s hT hTt hs).2.2
  exact And.intro hNoiseX (And.intro hSpeedX hGradX)

end TetrominoDeposition.Ages

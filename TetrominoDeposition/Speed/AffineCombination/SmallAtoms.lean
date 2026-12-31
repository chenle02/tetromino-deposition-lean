/-
Le Chen. Unit A3 AffineCombination: small self-contained pieces for `Small` —
zero mean of `mix` on the triple product, the `(1 - p)^m` probability bound on
the complement of the union of successful translates, and the final scalar
estimate.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.SmallClose

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

lemma mix_zero_mean {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
    {μ₁ μ₂ : Measure (Profile ℝ)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {l r u ν θ T : ℝ} (hyl : Integrable (Y X l u ν T) (μ₁.prod X.law))
    (hyr : Integrable (Y X r u ν T) (μ₂.prod X.law))
    (hzl : (∫ z, Y X l u ν T z ∂(μ₁.prod X.law)) = 0)
    (hzr : (∫ z, Y X r u ν T z ∂(μ₂.prod X.law)) = 0) :
    (∫ z, mix X l r u ν θ T z ∂((μ₁.prod μ₂).prod X.law)) = 0 := by
  have hI1 := mp_integrable (pi_l_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) hyl
  have hI2 := mp_integrable (pi_r_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) hyr
  have h1c : Integrable (fun z : (Profile ℝ × Profile ℝ) × Ω =>
      ((r - (u + θ)) / (r - l)) * Y X l u ν T (z.1.1, z.2)) ((μ₁.prod μ₂).prod X.law) :=
    hI1.const_mul ((r - (u + θ)) / (r - l))
  have h2c : Integrable (fun z : (Profile ℝ × Profile ℝ) × Ω =>
      (((u + θ) - l) / (r - l)) * Y X r u ν T (z.1.2, z.2)) ((μ₁.prod μ₂).prod X.law) :=
    hI2.const_mul (((u + θ) - l) / (r - l))
  have mp1 : (∫ z : (Profile ℝ × Profile ℝ) × Ω, Y X l u ν T (z.1.1, z.2)
      ∂((μ₁.prod μ₂).prod X.law)) = ∫ z, Y X l u ν T z ∂(μ₁.prod X.law) :=
    mp_integral (pi_l_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) (Y X l u ν T) hyl.aestronglyMeasurable
  have mp2 : (∫ z : (Profile ℝ × Profile ℝ) × Ω, Y X r u ν T (z.1.2, z.2)
      ∂((μ₁.prod μ₂).prod X.law)) = ∫ z, Y X r u ν T z ∂(μ₂.prod X.law) :=
    mp_integral (pi_r_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) (Y X r u ν T) hyr.aestronglyMeasurable
  have ea : (∫ z : (Profile ℝ × Profile ℝ) × Ω,
      ((r - (u + θ)) / (r - l)) * Y X l u ν T (z.1.1, z.2) +
        (((u + θ) - l) / (r - l)) * Y X r u ν T (z.1.2, z.2) ∂((μ₁.prod μ₂).prod X.law)) =
      (∫ z : (Profile ℝ × Profile ℝ) × Ω,
        ((r - (u + θ)) / (r - l)) * Y X l u ν T (z.1.1, z.2) ∂((μ₁.prod μ₂).prod X.law)) +
      ∫ z : (Profile ℝ × Profile ℝ) × Ω,
        (((u + θ) - l) / (r - l)) * Y X r u ν T (z.1.2, z.2) ∂((μ₁.prod μ₂).prod X.law) :=
    integral_add h1c h2c
  have em1 : (∫ z : (Profile ℝ × Profile ℝ) × Ω,
      ((r - (u + θ)) / (r - l)) * Y X l u ν T (z.1.1, z.2) ∂((μ₁.prod μ₂).prod X.law)) =
      ((r - (u + θ)) / (r - l)) * ∫ z : (Profile ℝ × Profile ℝ) × Ω,
        Y X l u ν T (z.1.1, z.2) ∂((μ₁.prod μ₂).prod X.law) :=
    integral_const_mul ((r - (u + θ)) / (r - l))
      (fun z : (Profile ℝ × Profile ℝ) × Ω => Y X l u ν T (z.1.1, z.2))
  have em2 : (∫ z : (Profile ℝ × Profile ℝ) × Ω,
      (((u + θ) - l) / (r - l)) * Y X r u ν T (z.1.2, z.2) ∂((μ₁.prod μ₂).prod X.law)) =
      (((u + θ) - l) / (r - l)) * ∫ z : (Profile ℝ × Profile ℝ) × Ω,
        Y X r u ν T (z.1.2, z.2) ∂((μ₁.prod μ₂).prod X.law) :=
    integral_const_mul (((u + θ) - l) / (r - l))
      (fun z : (Profile ℝ × Profile ℝ) × Ω => Y X r u ν T (z.1.2, z.2))
  have hzero1 : (∫ z : (Profile ℝ × Profile ℝ) × Ω, Y X l u ν T (z.1.1, z.2)
      ∂((μ₁.prod μ₂).prod X.law)) = 0 := mp1.trans hzl
  have hzero2 : (∫ z : (Profile ℝ × Profile ℝ) × Ω, Y X r u ν T (z.1.2, z.2)
      ∂((μ₁.prod μ₂).prod X.law)) = 0 := mp2.trans hzr
  calc (∫ z, mix X l r u ν θ T z ∂((μ₁.prod μ₂).prod X.law)) =
      ∫ z : (Profile ℝ × Profile ℝ) × Ω,
        ((r - (u + θ)) / (r - l)) * Y X l u ν T (z.1.1, z.2) +
          (((u + θ) - l) / (r - l)) * Y X r u ν T (z.1.2, z.2) ∂((μ₁.prod μ₂).prod X.law) := by
        rfl
    _ = _ := ea
    _ = _ := by rw [em1, em2]
    _ = 0 := by rw [hzero1, hzero2]; ring

lemma small_S_compl_le {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
    {μ₁ μ₂ : Measure (Profile ℝ)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {m : ℕ} {p : ℝ} {E : Fin m → Set Ω} (hind : iIndepSet E X.law)
    (hmeas : ∀ i, MeasurableSet (E i)) (hp : ∀ i, p ≤ X.law.real (E i)) :
    ((μ₁.prod μ₂).prod X.law).real
      (((fun z : (Profile ℝ × Profile ℝ) × Ω => z.2) ⁻¹' (⋃ i : Fin m, E i))ᶜ) ≤ (1 - p) ^ m := by
  have hS_meas : MeasurableSet (⋃ i : Fin m, E i) := MeasurableSet.iUnion hmeas
  have hp_eq := mp_real_preimage (pi_snd_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂))
    (S := (⋃ i : Fin m, E i)ᶜ) hS_meas.compl
  have heq : ((μ₁.prod μ₂).prod X.law).real
      (((fun z : (Profile ℝ × Profile ℝ) × Ω => z.2) ⁻¹' (⋃ i : Fin m, E i))ᶜ) =
      X.law.real ((⋃ i : Fin m, E i)ᶜ) := by
    rw [← Set.preimage_compl]
    exact hp_eq
  exact (le_of_eq heq).trans (compl_iUnion_real_le hind hmeas hp)

lemma small_final_scalar {η N IE IU Q L : ℝ} (hη : 0 < η)
    (hL : L = 2 * N) (hneg : N ≤ (η / 16 + IE) + (Q + IU))
    (hIE : IE ≤ η / 32) (hIU : IU ≤ η / 16) (hQ : Q < η / 16) :
    L < η := by
  rw [hL]
  linarith only [hneg, hIE, hIU, hQ, hη]

end A3
end Rays
end TetrominoDeposition.Speed

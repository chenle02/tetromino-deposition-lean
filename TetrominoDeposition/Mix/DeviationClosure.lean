/-
Le Chen. E:mix-13 with common constants. The upper bound is the second
moment of L:mix-a7. The lower bound couples the flat profile with the stationary one
(E:mix-12), whose increments are of the order of the root of the distance. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ScaleClosure
public import TetrominoDeposition.Mix.ShortfallTarget
public import TetrominoDeposition.Mix.LowerFirst
public import TetrominoDeposition.Mix.LogLower
public import TetrominoDeposition.Mix.EarlyMomentsClosure
public import TetrominoDeposition.Cell.CommonStationaryClosure
public import TetrominoDeposition.Cell.FixedVarianceTelescope
public import TetrominoDeposition.Cell.FixedVarianceRadius
public import TetrominoDeposition.Cell.FixedVarianceMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Graphical (Profile)
open Ages (Diagram repin)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The increments of the stationary profile are those of the evolved one in law, so they are
bounded by the coupling error at m bonds and twice the mean deviation of the flat score. -/
lemma profile_fluct {ν : Measure (Profile ℝ)} [IsProbabilityMeasure ν] {s e : ℝ} (hs : 0 ≤ s)
    (hv : X.Invariant ν)
    (hg : ∀ i : ℤ,
      let V := fun z : Profile ℝ × S =>
        (X.evolve s z.1 z.2 (i+1) - X.evolve s z.1 z.2 i) -
          (X.score 0 s 0 (i+1) z.2 - X.score 0 s 0 i z.2)
      Integrable V (ν.prod X.law) ∧ ∫ z, |V z| ∂ν.prod X.law ≤ e) (m : ℕ) :
    ∫ P, |P m| ∂ν ≤ m * e + 2 * X.fluct s 0 := by
  let G := fun (i : ℤ) (z : Profile ℝ × S) => X.evolve s z.1 z.2 i
  let H := fun (i : ℤ) (z : Profile ℝ × S) => X.score 0 s 0 i z.2
  obtain ⟨hY, hYe⟩ := Cell.FixedVariance.telescope G H e hg m
  have law := (hv.2 s hs).1
  have hP : ∫ P, |P m| ∂ν = ∫ z, |G m z - G 0 z| ∂ν.prod X.law := by
    have hf : AEStronglyMeasurable (fun P : Profile ℝ => |P m|) ν :=
      (continuous_abs.measurable.comp (measurable_pi_apply (m:ℤ))).aestronglyMeasurable
    exact (law.integral_comp hf).symm
  have gi := (Lower.gap_mean X s m).1.abs
  have hH : ∫ z : Profile ℝ × S, |priceGap X s m z.2| ∂ν.prod X.law =
      ∫ ω, |priceGap X s m ω| ∂X.law :=
    measurePreserving_snd.hasLaw.integral_comp gi.aestronglyMeasurable
  have hi : Integrable (fun z : Profile ℝ × S => |priceGap X s m z.2|) (ν.prod X.law) :=
    gi.comp_snd ν
  have split (z : Profile ℝ × S) : |G m z - G 0 z| ≤
      |(G m z - G 0 z) - (H m z - H 0 z)| + |priceGap X s m z.2| := by
    have h := abs_add_le ((G m z - G 0 z) - (H m z - H 0 z)) (H m z - H 0 z)
    rw [sub_add_cancel] at h
    rwa [priceGap, abs_sub_comm (X.score 0 s 0 0 z.2)]
  rw [hP]
  calc ∫ z, |G m z - G 0 z| ∂ν.prod X.law
      ≤ ∫ z, (|(G m z - G 0 z) - (H m z - H 0 z)| + |priceGap X s m z.2|) ∂ν.prod X.law :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hY.abs.add hi)
          (ae_of_all _ split)
    _ = ∫ z, |(G m z - G 0 z) - (H m z - H 0 z)| ∂ν.prod X.law +
        ∫ ω, |priceGap X s m ω| ∂X.law := by rw [integral_add hY.abs hi, hH]
    _ ≤ m * e + 2 * X.fluct s 0 := add_le_add hYe (Lower.gap_fluct X s m)

end OneDiagram

/-- **E:mix-13 with common constants.** -/
theorem uniformDeviation.{v} (hS : UniformScale.{v}) (hl : UniformProfileLower.{v})
    (hu : UniformProfileUpper.{v}) (hd : UniformDisplacement.{v})
    (hg : UniformProfileGradient.{v}) : UniformDeviation.{v} := by
  obtain ⟨h, h0, hl⟩ := hl
  obtain ⟨O, hu⟩ := hu
  obtain ⟨D, c, C, D0, -, -, hd⟩ := hd
  obtain ⟨K, s₁, K0, h₁, hg⟩ := hg
  obtain ⟨s₂, -, hS⟩ := scale_beyond hS (4 * K / h)
  refine ⟨h * (h / (4 * K)) / 4, D, max s₁ s₂, by positivity, D0, h₁.trans (le_max_left _ _),
    fun S _ X s A hs hA => ?_⟩
  have s1 : 1 ≤ s := h₁.trans ((le_max_left _ _).trans hs)
  have s0 : 0 ≤ s := zero_le_one.trans s1
  have A0 := hA.scale_pos
  obtain ⟨-, hi, hsq⟩ := (hd S X s A s1 hA).2 s s0 le_rfl
  have hm := (score_ae X s 0)
  have h2 : MemLp (X.score 0 s 0 0) 2 X.law := Cell.FixedVariance.lift_second hm hi
  refine ⟨h2, ?_, ?_, ?_⟩
  · obtain ⟨ν, hν⟩ := Cell.commonStationary X.α X.pos
    have hν : X.FlatLimit ν := (hν S X rfl).1
    have := hν.1
    have big : 1 ≤ h / (4 * K) * A := by
      have := (div_le_iff₀ h0).1 (hS S X s A ((le_max_right _ _).trans hs) hA)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    exact Cell.FixedVariance.radius_lower h0 K0 A0 big fun m hm =>
      ((hl S X ν hν m hm).2).trans (profile_fluct X s0 (hu S X ν hν).1
        (hg S X ν s A hν ((le_max_left _ _).trans hs) hA) m)
  · exact Real.le_sqrt_of_sq_le (fluct_variance X s h2)
  · rw [Real.sqrt_le_left (by positivity), ← variance_sub_const h2.aestronglyMeasurable
      (s * X.speed 0)]
    exact (variance_le_expectation_sq
      (h2.aestronglyMeasurable.sub aestronglyMeasurable_const)).trans hsq

end TetrominoDeposition.Mix

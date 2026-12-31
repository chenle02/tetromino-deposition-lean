/-
Le Chen. The time-averaged law μ_T on `Profile ℝ` of the profile in `SlopeLimit`, over a
uniform age in [0, T]. Its integrals are the time averages of `SlopeLimit` (Fubini). Book,
Chapter 14 (M8).
-/
module

public import TetrominoDeposition.Speed.SlopeProfile

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

/-- Lebesgue measure on [0, T] times the clock law. -/
abbrev agesLaw (T : ℝ) : Measure (ℝ × Ω) := (volume.restrict (Icc 0 T)).prod X.law

instance agesLaw_finite (T : ℝ) : IsFiniteMeasure (agesLaw X T) := by
  haveI := X.prob
  haveI : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  infer_instance

/-- The time-averaged law of the slope profile over [0, T]. -/
def avgLaw (u T : ℝ) : Measure (Profile ℝ) :=
  ENNReal.ofReal T⁻¹ • (agesLaw X T).map (fun z => slopeProfile X u z.1 z.2)

lemma avgLaw_prob (u : ℝ) {T : ℝ} (hT : 0 < T) : IsProbabilityMeasure (avgLaw X u T) := by
  haveI := X.prob
  constructor
  rw [avgLaw, smul_apply, Measure.map_apply_of_aemeasurable
    (slopeProfile_aemeasurable X _ u) MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
    Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Icc, measure_univ, mul_one,
    sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 hT.le), inv_mul_cancel₀ hT.ne',
    ENNReal.ofReal_one]

/-- Integrals against μ_T are time averages. -/
lemma avg_integral (u : ℝ) {T : ℝ} (hT : 0 < T) {φ : Profile ℝ → ℝ} (hφ : Measurable φ)
    {M : ℝ} (hM : ∀ P, |φ P| ≤ M) :
    ∫ P, φ P ∂avgLaw X u T = (∫ t in Icc 0 T, ∫ ω, φ (slopeProfile X u t ω) ∂X.law) / T := by
  have hG := slopeProfile_aemeasurable X (volume.restrict (Icc 0 T)) u
  have hint : Integrable (fun z : ℝ × Ω => φ (slopeProfile X u z.1 z.2)) (agesLaw X T) :=
    Integrable.of_bound (hφ.comp_aemeasurable hG).aestronglyMeasurable M
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hM _)
  rw [avgLaw, integral_smul_measure, integral_map hG hφ.aestronglyMeasurable,
    integral_prod _ hint, ENNReal.toReal_ofReal (inv_nonneg.2 hT.le), smul_eq_mul,
    inv_mul_eq_div]

/-- The time average in `SlopeLimit` is integrable on [0, T]. -/
lemma avg_integrableOn (u T : ℝ) {φ : Profile ℝ → ℝ} (hφ : Measurable φ)
    {M : ℝ} (hM : ∀ P, |φ P| ≤ M) :
    IntegrableOn (fun t => ∫ ω, φ (slopeProfile X u t ω) ∂X.law) (Icc 0 T) := by
  have hG := slopeProfile_aemeasurable X (volume.restrict (Icc 0 T)) u
  have hint : Integrable (fun z : ℝ × Ω => φ (slopeProfile X u z.1 z.2)) (agesLaw X T) :=
    Integrable.of_bound (hφ.comp_aemeasurable hG).aestronglyMeasurable M
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hM _)
  exact hint.integral_prod_left

/-- Lower integrals against μ_T, for the tightness bound. -/
lemma avg_lintegral (u T : ℝ) {φ : Profile ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ P, φ P ∂avgLaw X u T =
      ENNReal.ofReal T⁻¹ * ∫⁻ t in Icc 0 T, ∫⁻ ω, φ (slopeProfile X u t ω) ∂X.law := by
  have hG := slopeProfile_aemeasurable X (volume.restrict (Icc 0 T)) u
  haveI := X.prob
  rw [avgLaw, lintegral_smul_measure, lintegral_map' hφ.aemeasurable hG,
    lintegral_prod (fun z : ℝ × Ω => φ (slopeProfile X u z.1 z.2))
      (hφ.comp_aemeasurable hG), smul_eq_mul]

end TetrominoDeposition.Speed

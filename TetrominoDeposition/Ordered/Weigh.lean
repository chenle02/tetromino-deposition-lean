module

public import TetrominoDeposition.Ordered.ChangeTarget

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F A : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace A]
  {J b : ℕ} {ρ : Measure A}
  {P m : Measure Ω} {ν : Measure F} {w : Weights Ω} {B : Blocks Ω F J b}
  {U : Set Ω} {C q θ : ℝ}

open scoped ENNReal

private lemma scale_le (c : ℝ≥0∞) {μ σ : Measure Ω} (h : μ ≤ σ) : c • μ ≤ c • σ :=
  fun s => mul_le_mul_of_nonneg_left (h s) zero_le

private lemma density_le {μ σ : Measure Ω} (h : μ ≤ σ) (f : Ω → ℝ≥0∞) :
    μ.withDensity f ≤ σ.withDensity f := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs]
  exact lintegral_mono' (Measure.restrict_mono subset_rfl h) le_rfl

private lemma density_map {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {g : α → Ω} (hg : Measurable g) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f := by
  ext s hs
  rw [Measure.map_apply hg hs, withDensity_apply _ (hg hs), withDensity_apply _ hs,
      setLIntegral_map hs hf hg]
  rfl

/-- Turn the successful part of an unweighted law into a change. Use the
input density on the first projection and the same value on the second. -/
lemma weigh_pairs [IsFiniteMeasure (weighted P w)] {L : Set Ω} (hl : MeasurableSet L)
    {μ : Measure (Ω × Ω)} (hq : 0 < q) (hm : Measurable (mass w))
    (hlo : ENNReal.ofReal q • P.restrict L ≤ μ.map Prod.fst)
    (hhi : μ.map Prod.snd ≤ ENNReal.ofReal C • P)
    (he : ∀ᵐ z ∂μ, mass w z.1 = mass w z.2) :
    ∃ π : Measure (Ω × Ω), IsFiniteMeasure π ∧ π ≪ μ ∧
      (weighted P w).restrict L ≤ π.map Prod.fst ∧
      π.map Prod.snd ≤ ENNReal.ofReal (C / q) • weighted P w := by
  let f := fun x => ENNReal.ofReal (mass w x)
  let c := (ENNReal.ofReal q)⁻¹
  have hf : Measurable f := hm.ennreal_ofReal
  let π := c • μ.withDensity (f ∘ Prod.fst)
  have heq : μ.withDensity (f ∘ Prod.fst) = μ.withDensity (f ∘ Prod.snd) := by
    apply withDensity_congr_ae
    filter_upwards [he] with z hz
    simp only [Function.comp_apply, f, hz]
  have upper : π.map Prod.snd ≤ ENNReal.ofReal (C / q) • weighted P w := by
    unfold π
    rw [Measure.map_smul _ measurable_snd.aemeasurable, heq, density_map _ measurable_snd hf]
    have hi := density_le hhi f
    rw [withDensity_smul_measure] at hi
    refine (scale_le c hi).trans_eq ?_
    rw [smul_smul, ENNReal.ofReal_div_of_pos hq, div_eq_mul_inv, mul_comm c]
    rfl
  have hfin : IsFiniteMeasure π := by
    constructor
    have hi := upper univ
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
      smul_apply, smul_eq_mul] at hi
    exact hi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  refine ⟨π, hfin, ?_, ?_, upper⟩
  · intro s hs
    simp only [π, smul_apply, withDensity_absolutelyContinuous μ _ hs, smul_zero]
  · unfold π weighted
    rw [Measure.map_smul _ measurable_fst.aemeasurable, density_map _ measurable_fst hf,
      restrict_withDensity hl]
    have hi := density_le hlo f
    rw [withDensity_smul_measure] at hi
    refine le_trans ?_ (scale_le c hi)
    rw [smul_smul, show c = (ENNReal.ofReal q)⁻¹ from rfl, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top, one_smul]

end TetrominoDeposition.Ordered

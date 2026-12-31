/-
Le Chen. The integrals over cuts and clocks and their normalized form on the bulk. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.TimesTotal
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure Cut} [SigmaFinite ν]

/-- A nonnegative weight of finite total mass on a set of cuts. -/
lemma cut_integral {f : Cut × Ω → ℝ} (hf : Measurable f) (h0 : ∀ z, 0 ≤ f z) {A : Set Cut}
    (hA : MeasurableSet A) {v : ℝ} (hv : 0 ≤ v)
    (h : ∫⁻ ω, ∫⁻ o in A, ENNReal.ofReal (f (o,ω)) ∂ν ∂P ≤ ENNReal.ofReal v) :
    IntegrableOn f (A ×ˢ univ) (ν.prod P) ∧ 0 ≤ ∫ z in A ×ˢ univ, f z ∂ν.prod P ∧
      ∫ z in A ×ˢ univ, f z ∂ν.prod P ≤ v := by
  have he : ∫⁻ z in A ×ˢ univ, ENNReal.ofReal (f z) ∂ν.prod P =
      ∫⁻ ω, ∫⁻ o in A, ENNReal.ofReal (f (o,ω)) ∂ν ∂P := by
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod_symm' _ hf.ennreal_ofReal]
  refine ⟨⟨hf.aestronglyMeasurable, ?_⟩, integral_nonneg h0, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0), he]
    exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hf.aestronglyMeasurable, he]
    exact ENNReal.toReal_le_of_le_ofReal hv h

lemma cut_integrable {f : Cut × Ω → ℝ} (hf : Measurable f) (h0 : ∀ z, 0 ≤ f z) {v : ℝ}
    (hv : 0 ≤ v) (h : ∫⁻ ω, ∫⁻ o, ENNReal.ofReal (f (o,ω)) ∂ν ∂P ≤ ENNReal.ofReal v) :
    Integrable f (ν.prod P) ∧ 0 ≤ ∫ z, f z ∂ν.prod P ∧ ∫ z, f z ∂ν.prod P ≤ v := by
  have := cut_integral hf h0 MeasurableSet.univ hv (by simpa using h)
  simpa using this

/-- The normalized law on a set of cuts of finite positive measure. -/
lemma normal_integral {A : Set Cut} (h0 : ν A ≠ 0) (ht : ν A ≠ ⊤) (f : Cut × Ω → ℝ) (U : Set (Cut × Ω))
    (hU : MeasurableSet U) :
    ν.real A * ∫ z in U, f z ∂((ν A)⁻¹ • ν.restrict A).prod P =
      ∫ z in U ∩ A ×ˢ univ, f z ∂ν.prod P := by
  have hp : ((ν A)⁻¹ • ν.restrict A).prod P = (ν A)⁻¹ • (ν.prod P).restrict (A ×ˢ univ) := by
    rw [Measure.prod_smul_left, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hp, Measure.restrict_smul, integral_smul_measure, Measure.restrict_restrict hU,
    ENNReal.toReal_inv, smul_eq_mul, ← mul_assoc, Measure.real,
    mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨h0, ht⟩), one_mul]

lemma normal_whole {A : Set Cut} (h0 : ν A ≠ 0) (ht : ν A ≠ ⊤) (f : Cut × Ω → ℝ) :
    ν.real A * ∫ z, f z ∂((ν A)⁻¹ • ν.restrict A).prod P =
      ∫ z in A ×ˢ univ, f z ∂ν.prod P := by
  have := normal_integral (P := P) h0 ht f univ MeasurableSet.univ
  simpa using this

lemma normal_prob {A : Set Cut} (h0 : ν A ≠ 0) (ht : ν A ≠ ⊤) :
    IsProbabilityMeasure ((ν A)⁻¹ • ν.restrict A) := by
  constructor
  rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 ht]

/-- A property at almost every clock and cut holds almost everywhere for
the normalized product. -/
lemma normal_ae {A : Set Cut} (h0 : ν A ≠ 0) (ht : ν A ≠ ⊤) {p : Cut × Ω → Prop}
    (hp : MeasurableSet {z | p z}) (h : ∀ᵐ ω ∂P, ∀ᵐ o ∂ν, p (o,ω)) :
    ∀ᵐ z ∂((ν A)⁻¹ • ν.restrict A).prod P, p z := by
  haveI := normal_prob h0 ht
  have hs : ∀ᵐ w ∂P.prod ((ν A)⁻¹ • ν.restrict A), p w.swap := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun w : Ω × Cut => p w.swap)
      (measurable_swap hp)).mpr ?_
    filter_upwards [h] with ω hω
    exact Measure.ae_smul_measure (ae_restrict_of_ae hω) _
  rw [← Measure.prod_swap]
  exact (ae_map_iff measurable_swap.aemeasurable hp).mpr hs

end TetrominoDeposition.Exchange

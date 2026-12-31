module

public import TetrominoDeposition.Ordered.Guard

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

/-- The law of successful pairs is a subprobability. Keep the full change
law on the upper bound and use the input threshold only on the lower. -/
lemma success_marginals [IsProbabilityMeasure ρ] {g : Ω × A → Ω} (hg : Measurable g)
    {S : Set (Ω × A)} (hs : MeasurableSet S) {L : Set Ω} (hl : MeasurableSet L)
    (hlo : ∀ x ∈ L, ENNReal.ofReal q ≤ chance ρ S x)
    (hhi : (P.prod ρ).map g ≤ ENNReal.ofReal C • P)
    {V : Ω → Ω → Prop} (hv : ∀ᵐ z ∂P.prod ρ, z.1 ∈ L → z ∈ S → V z.1 (g z))
    (hm : MeasurableSet {z : Ω × Ω | V z.1 z.2}) :
    ∃ μ : Measure (Ω × Ω), ENNReal.ofReal q • P.restrict L ≤ μ.map Prod.fst ∧
      μ.map Prod.snd ≤ ENNReal.ofReal C • P ∧ ∀ᵐ z ∂μ, V z.1 z.2 := by
  let D := Prod.fst ⁻¹' L ∩ S
  have hD : MeasurableSet D := (hl.preimage measurable_fst).inter hs
  let M := (P.prod ρ).restrict D
  let pair := fun z : Ω × A => (z.1, g z)
  have hp : Measurable pair := measurable_fst.prodMk hg
  refine ⟨M.map pair, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hp]
    apply Measure.le_iff.mpr
    intro t ht
    change (ENNReal.ofReal q • P.restrict L) t ≤ (M.map Prod.fst) t
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply ht, Measure.map_apply measurable_fst ht]
    unfold M
    rw [Measure.restrict_apply (ht.preimage measurable_fst),
      Measure.prod_apply ((ht.preimage measurable_fst).inter hD),
      ← lintegral_indicator_const (ht.inter hl)]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ t ∩ L
    · rw [indicator_of_mem hx]
      exact (hlo x hx.2).trans (measure_mono fun a ha => ⟨hx.1, hx.2, ha⟩)
    · rw [indicator_of_notMem hx]
      exact zero_le
  · rw [Measure.map_map measurable_snd hp]
    exact (Measure.map_mono Measure.restrict_le_self hg).trans hhi
  · rw [ae_map_iff hp.aemeasurable hm]
    filter_upwards [ae_restrict_mem hD, ae_restrict_of_ae hv] with z hz hvz
    exact hvz hz.1 hz.2

end TetrominoDeposition.Ordered

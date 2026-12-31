/-
Le Chen. The density bound of a change made in translated coordinates, for random cuts,
when the change is kept only where it is exact. Book, Chapter 16.
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

@[expose] public section

open MeasureTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Exchange.Radii

variable {O X A : Type*} [MeasurableSpace O] [MeasurableSpace X] [MeasurableSpace A]
  {τ : Measure O} {ν : Measure X} {ρ : Measure A} [SFinite ν] [SFinite ρ]
  {lens back : O → X → X} {c : X → A → X} {K : ℝ≥0∞}

/-- The change in coordinates about the cut o, read back in the first coordinates. -/
def moved (lens back : O → X → X) (c : X → A → X) (z : (O × X) × A) : O × X :=
  (z.1.1, back z.1.1 (c (lens z.1.1 z.1.2) z.2))

lemma moved_meas (hl : Measurable (uncurry lens)) (hb : Measurable (uncurry back))
    (hc : Measurable (uncurry c)) : Measurable (moved lens back c) := by
  have h1 : Measurable fun z : (O × X) × A => c (lens z.1.1 z.1.2) z.2 :=
    hc.comp ((hl.comp measurable_fst).prodMk measurable_snd)
  exact measurable_fst.fst.prodMk (hb.comp (measurable_fst.fst.prodMk h1))

/-- The bound at each cut gives the bound for random cuts. -/
theorem moved_law (hl : Measurable (uncurry lens)) (hb : Measurable (uncurry back))
    (hc : Measurable (uncurry c)) (pl : ∀ o, MeasurePreserving (lens o) ν ν)
    (pb : ∀ o, MeasurePreserving (back o) ν ν)
    (h : (ν.prod ρ).map (uncurry c) ≤ K • ν) :
    ((τ.prod ν).prod ρ).map (moved lens back c) ≤ K • τ.prod ν := by
  have hm := moved_meas hl hb hc
  refine Measure.le_iff.2 fun E hE => ?_
  have pa := (measurePreserving_prodAssoc τ ν ρ).symm MeasurableEquiv.prodAssoc
  rw [Measure.map_apply hm hE, ← pa.measure_preimage (hm hE).nullMeasurableSet,
    Measure.prod_apply (pa.measurable (hm hE)),
    smul_apply, Measure.prod_apply hE, smul_eq_mul,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hE)]
  refine lintegral_mono fun o => ?_
  have hF : MeasurableSet (Prod.mk o ⁻¹' E) := measurable_prodMk_left hE
  have hB : MeasurableSet (back o ⁻¹' (Prod.mk o ⁻¹' E)) := (pb o).measurable hF
  have p2 : MeasurePreserving (Prod.map (lens o) (id : A → A)) (ν.prod ρ) (ν.prod ρ) :=
    (pl o).prod (MeasurePreserving.id ρ)
  calc (ν.prod ρ) (Prod.map (lens o) id ⁻¹' (uncurry c ⁻¹' (back o ⁻¹' (Prod.mk o ⁻¹' E))))
      = (ν.prod ρ).map (uncurry c) (back o ⁻¹' (Prod.mk o ⁻¹' E)) := by
        rw [p2.measure_preimage (hc hB).nullMeasurableSet, Measure.map_apply hc hB]
    _ ≤ (K • ν) (back o ⁻¹' (Prod.mk o ⁻¹' E)) := h _
    _ = K * ν (Prod.mk o ⁻¹' E) := by
        rw [smul_apply, smul_eq_mul, (pb o).measure_preimage hF.nullMeasurableSet]

/-- A map that is the change or the identity at every point costs one more unit. -/
theorem kept_law [IsProbabilityMeasure ρ] {out : (O × X) × A → O × X} (ho : Measurable out)
    (hl : Measurable (uncurry lens)) (hb : Measurable (uncurry back))
    (hc : Measurable (uncurry c)) (pl : ∀ o, MeasurePreserving (lens o) ν ν)
    (pb : ∀ o, MeasurePreserving (back o) ν ν)
    (h : (ν.prod ρ).map (uncurry c) ≤ K • ν)
    (hk : ∀ z, out z = z.1 ∨ out z = moved lens back c z) :
    ((τ.prod ν).prod ρ).map out ≤ (K+1) • τ.prod ν := by
  refine Measure.le_iff.2 fun E hE => ?_
  rw [Measure.map_apply ho hE]
  have hs : out ⁻¹' E ⊆ moved lens back c ⁻¹' E ∪ Prod.fst ⁻¹' E := by
    intro z hz
    rcases hk z with h1 | h1
    · exact Or.inr (by simpa only [mem_preimage, h1] using hz)
    · exact Or.inl (by simpa only [mem_preimage, h1] using hz)
  have h1 := moved_law (τ := τ) hl hb hc pl pb h E
  rw [Measure.map_apply (moved_meas hl hb hc) hE] at h1
  have h2 : ((τ.prod ν).prod ρ) (Prod.fst ⁻¹' E) = (τ.prod ν) E :=
    measurePreserving_fst.measure_preimage hE.nullMeasurableSet
  calc _ ≤ _ := measure_mono hs
    _ ≤ _ := measure_union_le _ _
    _ ≤ (K • τ.prod ν) E + (τ.prod ν) E := add_le_add h1 h2.le
    _ = ((K+1) • τ.prod ν) E := by
      simp only [smul_apply, smul_eq_mul, add_mul, one_mul]

end TetrominoDeposition.Exchange.Radii

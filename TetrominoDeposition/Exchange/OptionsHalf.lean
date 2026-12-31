/-
Le Chen. The join J2, the part with probabilities. The path estimates concern a pair of
independent systems, the original clocks give one of them. Outside a small event some second
system makes the pair good. Book, Chapter 16.
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Exchange

variable {A B Ω : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω]

/-- The set T of bad pairs need not be measurable. -/
theorem half_bad (θ : Measure A) (ν : Measure B) [IsProbabilityMeasure θ]
    [IsProbabilityMeasure ν] (T : Set (A × B)) :
    ∃ E : Set B, MeasurableSet E ∧ ν E ≤ (θ.prod ν) T ∧ ∀ x ∉ E, ∃ y, (y,x) ∉ T := by
  let T' := toMeasurable (θ.prod ν) T
  have mT : MeasurableSet T' := measurableSet_toMeasurable _ _
  have mf : Measurable fun x => θ ((fun y => (y,x)) ⁻¹' T') := measurable_measure_prodMk_right mT
  refine ⟨{x | 1 ≤ θ ((fun y => (y,x)) ⁻¹' T')},measurableSet_le measurable_const mf,?_,?_⟩
  · have hm := mul_meas_ge_le_lintegral₀ (μ := ν) mf.aemeasurable 1
    rw [one_mul] at hm
    refine hm.trans_eq ?_
    rw [← Measure.prod_apply_symm mT,measure_toMeasurable]
  · intro x hx
    by_contra hc
    push Not at hc
    refine hx ?_
    have : (fun y => (y,x)) ⁻¹' T' = Set.univ :=
      Set.eq_univ_of_forall fun y => subset_toMeasurable _ _ (hc y)
    change 1 ≤ θ _
    rw [this,measure_univ]

/-- The same for the clocks of a given space, where the half x is read by h, and the pair is
seen through a map σ that keeps the law, such as a change of origin. The second half can be
taken in any given set of full measure. -/
theorem half_event {C : Type*} [MeasurableSpace C] {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Measure A} {ν : Measure B} [IsProbabilityMeasure θ] [IsProbabilityMeasure ν]
    {κ : Measure C} {h : Ω → B} (hh : MeasurePreserving h P ν) {σ : A × B → C}
    (hσ : MeasurePreserving σ (θ.prod ν) κ) (T : Set C) {G : A × B → Prop}
    (hG : ∀ᵐ z ∂θ.prod ν, G z) :
    ∃ E : Set Ω, MeasurableSet E ∧ P E ≤ κ T ∧ ∀ ω ∉ E, ∃ y, σ (y,h ω) ∉ T ∧ G (y,h ω) := by
  obtain ⟨E,mE,hE,hg⟩ := half_bad θ ν (σ ⁻¹' T ∪ {z | ¬ G z})
  refine ⟨h ⁻¹' E,hh.measurable mE,?_,fun ω hω => ?_⟩
  · rw [hh.measure_preimage mE.nullMeasurableSet]
    refine hE.trans ((measure_union_le _ _).trans ?_)
    rw [show (θ.prod ν) {z | ¬ G z} = 0 from ae_iff.mp hG,add_zero]
    calc _ ≤ (θ.prod ν) (σ ⁻¹' toMeasurable κ T) :=
          measure_mono (Set.preimage_mono (subset_toMeasurable _ _))
      _ = κ T := by
          rw [hσ.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
            measure_toMeasurable]
  · obtain ⟨y,hy⟩ := hg (h ω) hω
    exact ⟨y,fun k => hy (.inl k),not_not.mp fun k => hy (.inr k)⟩

/-- One event for finitely many origins, which also discards the clocks without a property H
that holds almost surely. At each origin all the bad sets go into one T i, since each use gives
its own second half. -/
theorem half_events {C ι : Type*} [MeasurableSpace C] {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Measure A} {ν : Measure B} [IsProbabilityMeasure θ] [IsProbabilityMeasure ν]
    {κ : Measure C} {h : Ω → B} (hh : MeasurePreserving h P ν) (I : Finset ι)
    {σ : ι → A × B → C} (hσ : ∀ i, MeasurePreserving (σ i) (θ.prod ν) κ) (T : ι → Set C)
    {G : ι → A × B → Prop} (hG : ∀ i, ∀ᵐ z ∂θ.prod ν, G i z) {H : Ω → Prop}
    (hH : ∀ᵐ ω ∂P, H ω) :
    ∃ E : Set Ω, MeasurableSet E ∧ P E ≤ ∑ i ∈ I, κ (T i) ∧
      ∀ ω ∉ E, H ω ∧ ∀ i ∈ I, ∃ y, σ i (y,h ω) ∉ T i ∧ G i (y,h ω) := by
  choose E mE hE hg using fun i => half_event hh (hσ i) (T i) (hG i)
  let O := toMeasurable P {ω | ¬ H ω}
  have h0 : P O = 0 := (measure_toMeasurable _).trans (ae_iff.mp hH)
  refine ⟨O ∪ ⋃ i ∈ I, E i,(measurableSet_toMeasurable _ _).union
    (Finset.measurableSet_biUnion I fun i _ => mE i),?_,fun ω hω => ⟨?_,fun i hi => hg i ω ?_⟩⟩
  · refine (measure_union_le _ _).trans ?_
    rw [h0,zero_add]
    exact (measure_biUnion_finset_le I E).trans (Finset.sum_le_sum fun i _ => hE i)
  · by_contra hc
    exact hω (.inl (subset_toMeasurable _ _ hc))
  · exact fun k => hω (.inr (Set.mem_biUnion (Finset.mem_coe.mpr hi) k))

/-- Outside a set of twice the measure of T, less than half of the first coordinates are bad. -/
lemma half_small (θ : Measure A) (ν : Measure B) [IsProbabilityMeasure θ]
    [IsProbabilityMeasure ν] (T : Set (A × B)) :
    ∃ E : Set B, MeasurableSet E ∧ ν E ≤ 2 * (θ.prod ν) T ∧
      ∀ x ∉ E, θ {y | (y,x) ∈ T} < 2⁻¹ := by
  let T' := toMeasurable (θ.prod ν) T
  have mT : MeasurableSet T' := measurableSet_toMeasurable _ _
  have mf : Measurable fun x => θ ((fun y => (y,x)) ⁻¹' T') := measurable_measure_prodMk_right mT
  refine ⟨{x | 2⁻¹ ≤ θ ((fun y => (y,x)) ⁻¹' T')},measurableSet_le measurable_const mf,?_,?_⟩
  · have hm := mul_meas_ge_le_lintegral₀ (μ := ν) mf.aemeasurable 2⁻¹
    rw [← Measure.prod_apply_symm mT,measure_toMeasurable] at hm
    calc _ = 2 * (2⁻¹ * ν {x | 2⁻¹ ≤ θ ((fun y => (y,x)) ⁻¹' T')}) := by
          rw [← mul_assoc,ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,one_mul]
      _ ≤ _ := mul_le_mul' le_rfl hm
  · intro x hx
    have hs : {y | (y,x) ∈ T} ⊆ (fun y => (y,x)) ⁻¹' T' := fun y hy =>
      subset_toMeasurable (θ.prod ν) T hy
    exact (measure_mono hs).trans_lt (not_le.mp hx)

/-- `half_events` with one more bad set T₀, which speaks of all origins at once and is counted
once, not for each origin. At each origin one second half avoids both T₀ and T i. -/
theorem half_shared {C ι : Type*} [MeasurableSpace C] {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Measure A} {ν : Measure B} [IsProbabilityMeasure θ] [IsProbabilityMeasure ν]
    {κ : Measure C} {h : Ω → B} (hh : MeasurePreserving h P ν) (T₀ : Set (A × B)) (I : Finset ι)
    {σ : ι → A × B → C} (hσ : ∀ i, MeasurePreserving (σ i) (θ.prod ν) κ) (T : ι → Set C)
    {G : ι → A × B → Prop} (hG : ∀ i, ∀ᵐ z ∂θ.prod ν, G i z) {H : Ω → Prop}
    (hH : ∀ᵐ ω ∂P, H ω) :
    ∃ E : Set Ω, MeasurableSet E ∧ P E ≤ 2 * ((θ.prod ν) T₀ + ∑ i ∈ I, κ (T i)) ∧
      ∀ ω ∉ E, H ω ∧ ∀ i ∈ I, ∃ y, (y,h ω) ∉ T₀ ∧ σ i (y,h ω) ∉ T i ∧ G i (y,h ω) := by
  obtain ⟨E₀,mE₀,hE₀,hg₀⟩ := half_small θ ν T₀
  choose E mE hE hg using fun i => half_small θ ν (σ i ⁻¹' T i ∪ {z | ¬ G i z})
  have hE' (i) : ν (E i) ≤ 2 * κ (T i) := by
    refine (hE i).trans (mul_le_mul' le_rfl ((measure_union_le _ _).trans ?_))
    rw [show (θ.prod ν) {z | ¬ G i z} = 0 from ae_iff.mp (hG i),add_zero]
    calc _ ≤ (θ.prod ν) (σ i ⁻¹' toMeasurable κ (T i)) :=
          measure_mono (Set.preimage_mono (subset_toMeasurable _ _))
      _ = κ (T i) := by
          rw [(hσ i).measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
            measure_toMeasurable]
  let O := toMeasurable P {ω | ¬ H ω}
  have h0 : P O = 0 := (measure_toMeasurable _).trans (ae_iff.mp hH)
  have mU : MeasurableSet (E₀ ∪ ⋃ i ∈ I, E i) :=
    mE₀.union (Finset.measurableSet_biUnion I fun i _ => mE i)
  refine ⟨O ∪ h ⁻¹' (E₀ ∪ ⋃ i ∈ I, E i),(measurableSet_toMeasurable _ _).union
    (hh.measurable mU),?_,fun ω hω => ⟨?_,fun i hi => ?_⟩⟩
  · refine (measure_union_le _ _).trans ?_
    rw [h0,zero_add,hh.measure_preimage mU.nullMeasurableSet,mul_add,Finset.mul_sum]
    exact (measure_union_le _ _).trans (add_le_add hE₀
      ((measure_biUnion_finset_le I E).trans (Finset.sum_le_sum fun i _ => hE' i)))
  · by_contra hc
    exact hω (.inl (subset_toMeasurable _ _ hc))
  · have k0 := hg₀ (h ω) fun k => hω (.inr (.inl k))
    have k1 := hg i (h ω) fun k => hω (.inr (.inr (Set.mem_biUnion (Finset.mem_coe.mpr hi) k)))
    have k2 := (measure_union_le (μ := θ) {y | (y,h ω) ∈ T₀}
      {y | (y,h ω) ∈ σ i ⁻¹' T i ∪ {z | ¬ G i z}}).trans_lt (ENNReal.add_lt_add k0 k1)
    rw [ENNReal.inv_two_add_inv_two] at k2
    by_contra hc
    push Not at hc
    refine absurd k2 (not_lt.mpr ?_)
    rw [← measure_univ (μ := θ)]
    refine measure_mono fun y _ => ?_
    by_cases y0 : (y,h ω) ∈ T₀
    · exact .inl y0
    · by_cases y1 : σ i (y,h ω) ∈ T i
      · exact .inr (.inl y1)
      · exact .inr (.inr (hc y y0 y1))

end TetrominoDeposition.Exchange

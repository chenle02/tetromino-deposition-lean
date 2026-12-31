/-
Le Chen. Removal of the coins from the common start. A start with loss D
is found with coins, except on an event of small probability. On the clocks where the coins
succeed with probability at least 1/2 there is a start with loss at most twice the mean of D
over the successful coins. The first such start is read from the clocks alone.
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Prod
public import TetrominoDeposition.Graphical.Selection

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix.Comparison

/-- The first site with a property, in a fixed order of the sites. -/
def firstSite (p : ℤ → Prop) : ℤ :=
  Graphical.pick (fun z => p z ∧ ∀ z', p z' → Encodable.encode z ≤ Encodable.encode z') id 0

lemma firstSite_spec {p : ℤ → Prop} (h : ∃ z, p z) : p (firstSite p) := by
  obtain ⟨z, hz, hm⟩ := WellFounded.has_min (measure (Encodable.encode : ℤ → ℕ)).wf {z | p z} h
  have hz' : p z ∧ ∀ z', p z' → Encodable.encode z ≤ Encodable.encode z' :=
    ⟨hz, fun z' h' => not_lt.mp (hm z' h')⟩
  have e : firstSite p = z := Graphical.pick_eq _ _ ⟨hz', fun z' h' =>
    Encodable.encode_injective ((h'.2 z hz).antisymm (hz'.2 z' h'.1))⟩
  rw [e]
  exact hz

variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U] {P : Measure Ω} {Q : Measure U}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma firstSite_meas {p : Ω → ℤ → Prop} (h : ∀ z, MeasurableSet {ω | p ω z}) :
    Measurable fun ω => firstSite (p ω) := by
  refine Graphical.measurable_pick (f := fun _ => id) (a := fun _ => 0) (fun z => ?_)
    (fun _ => measurable_const) measurable_const
  have e : {ω | p ω z ∧ ∀ z', p ω z' → Encodable.encode z ≤ Encodable.encode z'} =
      {ω | p ω z} ∩ ⋂ z' : ℤ, ({ω | p ω z'}ᶜ ∪ {_ω | Encodable.encode z ≤ Encodable.encode z'}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [e]
  exact (h z).inter (MeasurableSet.iInter fun z' => (h z').compl.union (MeasurableSet.const _))

/-- **Removal of the coins.** `T ω z l` says that z is a start with loss at most l. -/
theorem remove_coins {A : Set (Ω × U)} (hA : MeasurableSet A) {D : Ω × U → ℝ} (hD0 : ∀ p, 0 ≤ D p)
    (hD : Integrable D (P.prod Q)) {T : Ω → ℤ → ℝ → Prop} {G : Ω → Prop} (hG : ∀ᵐ ω ∂P, G ω)
    (hT : ∀ᵐ ω ∂P, ∀ u, (ω, u) ∈ A → ∃ z, T ω z (D (ω, u)))
    (mono : ∀ ω z l l', l ≤ l' → T ω z l → T ω z l')
    (meas : ∀ z, ∀ L : Ω → ℝ, Measurable L → MeasurableSet {ω | T ω z (L ω)}) :
    ∃ (E : Set Ω) (x : Ω → ℤ) (L : Ω → ℝ), MeasurableSet E ∧ Measurable x ∧ Integrable L P ∧
      (∀ ω ∈ E, G ω ∧ T ω (x ω) (L ω)) ∧
      ∫ ω in E, L ω ∂P ≤ 2 * ∫ p in A, D p ∂P.prod Q ∧
      P.real Eᶜ ≤ 2 * (P.prod Q).real Aᶜ := by
  let L₀ : Ω → ℝ := fun ω => 2 * ∫ u, A.indicator D (ω, u) ∂Q
  have hAi : Integrable (A.indicator D) (P.prod Q) := hD.indicator hA
  have hL₀ : Integrable L₀ P := hAi.integral_prod_left.const_mul 2
  let L := hL₀.aestronglyMeasurable.mk L₀
  have hLm : Measurable L := hL₀.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hLe : L₀ =ᵐ[P] L := hL₀.aestronglyMeasurable.ae_eq_mk
  have hLi : Integrable L P := hL₀.congr hLe
  have hL0 : 0 ≤ᵐ[P] L := hLe.mono fun ω h => by
    rw [← h]
    exact mul_nonneg two_pos.le (integral_nonneg fun u => indicator_nonneg (fun p _ => hD0 p) _)
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.mp hG)
  let V : Set Ω := ⋃ z, {ω | T ω z (L ω)}
  have hV : MeasurableSet V := MeasurableSet.iUnion fun z => meas z L hLm
  refine ⟨V ∩ Zᶜ, fun ω => firstSite fun z => T ω z (L ω), L, hV.inter hZm.compl,
    firstSite_meas fun z => meas z L hLm, hLi, fun ω hω => ⟨?_, ?_⟩, ?_, ?_⟩
  · by_contra h
    exact hω.2 (hZ h)
  · exact firstSite_spec (mem_iUnion.mp hω.1)
  · refine (setIntegral_le_integral hLi hL0).trans (le_of_eq ?_)
    rw [← integral_congr_ae hLe, integral_const_mul, ← integral_indicator hA,
      integral_prod _ hAi]
  · have hs : ∀ᵐ ω ∂P, ω ∈ (V ∩ Zᶜ)ᶜ → ω ∈ {ω | (2⁻¹ : ℝ≥0∞) ≤ Q (Prod.mk ω ⁻¹' Aᶜ)} := by
      have hZ1 : ∀ᵐ ω ∂P, ω ∉ Z := measure_eq_zero_iff_ae_notMem.mp hZ0
      filter_upwards [hT, hLe, hAi.prod_right_ae, hZ1] with ω h1 h2 h3 h4 hω
      by_contra hlt
      have hAω : MeasurableSet (Prod.mk ω ⁻¹' A) := measurable_prodMk_left hA
      have hlt' : Q (Prod.mk ω ⁻¹' A)ᶜ < 2⁻¹ := not_le.mp hlt
      have half : (1 / 2 : ℝ) ≤ Q.real (Prod.mk ω ⁻¹' A) := by
        have h5 : Q.real (Prod.mk ω ⁻¹' A)ᶜ ≤ 1 / 2 := by
          have := ENNReal.toReal_mono (by simp) hlt'.le
          simpa [Measure.real] using this
        rw [probReal_compl_eq_one_sub hAω] at h5
        linarith
      have h0 : Q (Prod.mk ω ⁻¹' A) ≠ 0 := fun h => by
        simp only [Measure.real, h, ENNReal.toReal_zero] at half
        linarith
      have hi : IntegrableOn (fun u => D (ω, u)) (Prod.mk ω ⁻¹' A) Q := by
        rw [← integrable_indicator_iff hAω]
        exact h3
      obtain ⟨u, hu, hle⟩ := exists_le_setAverage h0 (measure_ne_top _ _) hi
      obtain ⟨z, hz⟩ := h1 u hu
      refine hω ⟨mem_iUnion.mpr ⟨z, mono ω z _ _ (hle.trans ?_) hz⟩, h4⟩
      rw [← h2, setAverage_eq, smul_eq_mul, ← integral_indicator hAω]
      have hI : 0 ≤ ∫ u, (Prod.mk ω ⁻¹' A).indicator (fun u => D (ω, u)) u ∂Q :=
        integral_nonneg fun u => indicator_nonneg (fun v _ => hD0 _) u
      refine mul_le_mul_of_nonneg_right ?_ hI
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    have hm := mul_meas_ge_le_lintegral₀ (μ := P)
      (measurable_measure_prodMk_left (ν := Q) hA.compl).aemeasurable (2⁻¹ : ℝ≥0∞)
    rw [← Measure.prod_apply hA.compl] at hm
    have h1 : P (V ∩ Zᶜ)ᶜ ≤ 2 * (P.prod Q) Aᶜ := by
      calc P (V ∩ Zᶜ)ᶜ ≤ P {ω | (2⁻¹ : ℝ≥0∞) ≤ Q (Prod.mk ω ⁻¹' Aᶜ)} := measure_mono_ae hs
        _ = 2 * (2⁻¹ * P {ω | (2⁻¹ : ℝ≥0∞) ≤ Q (Prod.mk ω ⁻¹' Aᶜ)}) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
        _ ≤ _ := mul_le_mul_right hm 2
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    simpa [Measure.real, ENNReal.toReal_mul] using h2

end TetrominoDeposition.Mix.Comparison

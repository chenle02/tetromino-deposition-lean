/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Conditional probabilities on actual clocks.
Adapted from Exchange.OptionsChain. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofRenewal

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill

open Graphical (Counts good regular ring Clocks Time)
open Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

open Cell (AxisZ)

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure AxisZ} {X : Ω × Ω → AxisZ}

/-- The same auxiliary pair supplies both tests. The union bound uses only their marginals. -/
lemma two_tests [IsProbabilityMeasure μ] (ha : MeasurePreserving X (P.prod P) μ) {G : Set AxisZ}
    (hG : MeasurableSet G) (h : 1-1/10 ≤ μ.real G) {A : Set Ω}
    (hAm : MeasurableSet A) (hAp : 9/10 ≤ P.real A) {B : Ω × Ω → Prop}
    (hB : ∀ᵐ y ∂P.prod P, y.2 ∈ A → X y ∈ G → B y) : (P.prod P) {y | ¬ B y} ≤ 2⁻¹ := by
  have hA : (P.prod P) {y | y.2 ∉ A} ≤ ENNReal.ofReal (1/10) := by
    have e : (P.prod P) {y | y.2 ∉ A} = P Aᶜ :=
      measurePreserving_snd.measure_preimage hAm.compl.nullMeasurableSet
    rw [e,← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [probReal_compl_eq_one_sub hAm]
    linarith
  have h1 : (P.prod P) {y | X y ∉ G} ≤ ENNReal.ofReal (1/10) := by
    have e : (P.prod P) {y | X y ∉ G} = μ Gᶜ :=
      ha.measure_preimage hG.compl.nullMeasurableSet
    rw [e,← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [probReal_compl_eq_one_sub hG]
    linarith
  calc (P.prod P) {y | ¬ B y} ≤ (P.prod P) ({y | y.2 ∉ A} ∪ {y | X y ∉ G}) := by
        refine measure_mono_ae ?_
        filter_upwards [hB] with y hy hn
        by_contra hc
        rw [mem_union,not_or] at hc
        exact hn (hy (not_not.mp hc.1) (not_not.mp hc.2))
    _ ≤ ENNReal.ofReal (1/10) + ENNReal.ofReal (1/10) :=
        (measure_union_le _ _).trans (add_le_add hA h1)
    _ ≤ ENNReal.ofReal 2⁻¹ := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
    _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos,ENNReal.ofReal_ofNat]

lemma half_of (ha : MeasurePreserving X (P.prod P) μ) {b : Boxes Index} {j : ℕ} {a : Index}
    {E : Set AxisZ} (hE : MeasurableSet E) {Y : AxisZ}
    (h : (P.prod P) {y | renew b j a Y (X y) ∉ E} ≤ 2⁻¹) :
    Y ∈ b.half μ j a E := by
  have hf : Measurable fun y => renew b j a Y y :=
    (fillBox_meas _ _ _).comp (measurable_const.prodMk measurable_id)
  have hm : MeasurableSet {y | renew b j a Y (X y) ∈ E} := (hf.comp ha.measurable) hE
  have e : average μ (b.lo j a) (b.hi j a) (b.sites j a) (E.indicator 1) Y =
        (P.prod P) {y | renew b j a Y (X y) ∈ E} := by
    rw [← lintegral_indicator_one hm]
    exact (ha.lintegral_comp ((measurable_one.indicator hE).comp hf)).symm
  change 2⁻¹ ≤ average _ _ _ _ _ _
  rw [e]
  have h1 := prob_add_prob_compl (μ := P.prod P) hm
  by_contra hc
  have h2 := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by simp) h) (not_le.mp hc) h
  rw [ENNReal.inv_two_add_inv_two] at h2
  exact h2.ne h1

end TetrominoDeposition.Sh.Upright.Refill

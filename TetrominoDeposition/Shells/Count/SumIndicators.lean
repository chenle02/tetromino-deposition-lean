/-
Le Chen. Expand the first counted index in the moment. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Test

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ)

variable {Y : Type*} [MeasurableSpace Y] {I : Type} [Fintype I]

lemma tally_meas {G : Centre → Set AxisZ} {E : Centre → Set (AxisZ × Y)}
    (hg : ∀ a, MeasurableSet (G a)) (he : ∀ a, MeasurableSet (E a)) (z : I → Centre) :
    Measurable (tally G E z) := by
  unfold tally
  exact Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.indicator ((he (z i)).inter (measurable_fst (hg (z i))))

lemma sum_indicators {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {H : Set Ω} (hH : MeasurableSet H) (F : I → Set Ω) (hf : ∀ i, MeasurableSet (F i))
    {g : Ω → ℝ≥0∞} (hg : Measurable g) :
    (∑ i, ∫⁻ w, (H ∩ F i).indicator g w ∂ρ) =
      ∫⁻ w in H, (∑ i, (F i).indicator (fun _ => (1:ℝ≥0∞)) w) * g w ∂ρ := by
  have hm (i : I) (_ : i ∈ Finset.univ) := hg.indicator (hH.inter (hf i))
  rw [← lintegral_finsetSum _ hm, ← lintegral_indicator hH]
  refine lintegral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ H
  · rw [Set.indicator_of_mem hw,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w ∈ F i <;> simp [Set.indicator,hw,hi]
  · simp [Set.indicator,hw]

lemma tally_power {ρ : Measure (AxisZ × Y)}
    {H : Set (AxisZ × Y)} (hH : MeasurableSet H)
    {G : Centre → Set AxisZ} {E : Centre → Set (AxisZ × Y)}
    (hg : ∀ a, MeasurableSet (G a)) (he : ∀ a, MeasurableSet (E a))
    (z : I → Centre) (p : ℕ) :
    (∫⁻ w in H, tally G E z w ^ (p+1) ∂ρ) =
      ∑ i, ∫⁻ w, (H ∩ (E (z i) ∩ Prod.fst ⁻¹' G (z i))).indicator
        (fun w => tally G E z w ^ p) w ∂ρ := by
  rw [sum_indicators ρ hH (fun i => E (z i) ∩ Prod.fst ⁻¹' G (z i))
    (fun i => (he _).inter (measurable_fst (hg _))) ((tally_meas hg he z).pow_const p)]
  simp only [pow_succ',tally]

end TetrominoDeposition.Shells.Count

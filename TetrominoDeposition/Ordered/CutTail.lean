module

public import TetrominoDeposition.Ordered.Parity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω O X : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace X]
  {m : ℕ} {τ : Measure O} {Q : Measure X} {ε η : ℝ}

lemma excess_meas {E : Fin m → Set Ω} (he : ∀ i, MeasurableSet (E i)) :
    MeasurableSet (excess E) := by
  have hc : Measurable (failures E) := by
    apply Finset.measurable_sum
    intro i _
    exact Measurable.ite (he i) measurable_const measurable_const
  exact measurableSet_lt measurable_const (measurable_const.mul hc)

/-- Integrate only after applying the parity estimate to each section. -/
lemma CutTest.tail [IsProbabilityMeasure τ] [IsProbabilityMeasure Q]
    {E : Fin m → Set (O × X)} (h : CutTest τ Q ε E) (hε : 0 ≤ ε) (he : ε ≤ 1) :
    (τ.prod Q).real (excess E) ≤ 2 * (2*ε)^m := by
  have hl : (τ.prod Q) (excess E) ≤ ENNReal.ofReal (2 * (2*ε)^m) := by
    rw [Measure.prod_apply (excess_meas h.1)]
    apply le_trans _ (show (∫⁻ _ : O, ENNReal.ofReal (2 * (2*ε)^m) ∂τ) ≤ _ from by simp)
    apply lintegral_mono_ae
    filter_upwards [h.2] with o ho
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (ho.tail hε he)
  simpa only [measureReal_def, ENNReal.toReal_ofReal (show 0 ≤ 2 * (2*ε)^m by positivity)]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top hl

def Tests.discard (T : Tests Ω m) :=
  excess T.shell ∪ excess T.extra ∪ excess T.guard

lemma FrequencyLaws.discard_meas {T : Tests (O × X) m} (h : FrequencyLaws τ Q T ε η) :
    MeasurableSet T.discard :=
  ((excess_meas h.shell_meas).union (excess_meas h.extra.1)).union (excess_meas h.guard.1)

lemma FrequencyLaws.discard_bound [IsProbabilityMeasure τ] [IsProbabilityMeasure Q]
    {T : Tests (O × X) m} (h : FrequencyLaws τ Q T ε η) (hε : 0 ≤ ε) (he : ε ≤ 1) :
    (τ.prod Q).real T.discard ≤ η + 4 * (2*ε)^m := by
  have h12 := (measureReal_union_le _ _).trans (add_le_add h.shell_tail (h.extra.tail hε he))
  apply ((measureReal_union_le _ _).trans (add_le_add h12 (h.guard.tail hε he))).trans
  linarith

end TetrominoDeposition.Ordered

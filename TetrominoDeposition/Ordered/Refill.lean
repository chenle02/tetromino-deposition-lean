module

public import TetrominoDeposition.Ordered.Target

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
  {P : Measure Ω} {ν : Measure F} {w : Weights Ω} {r s : Radius Ω F}

namespace FixedLaws

lemma joint_meas (h : FixedLaws P ν w r) : MeasurableSet r.joint := by
  rw [show r.joint = ⋂ i, r.windows i from by ext; simp [Radius.joint]]
  exact MeasurableSet.iInter h.windows_meas

lemma good_meas [IsProbabilityMeasure ν] (h : FixedLaws P ν w r) :
    MeasurableSet (good ν r) := by
  have hm := (h.shell_meas.diff h.joint_meas).preimage h.fill_law.measurable
  exact h.shell_meas.inter
    ((measurable_measure_prodMk_left (ν := ν) hm) (measurableSet_singleton 0))

/-- Refill with the same law. Every section of the bad stopping event is null:
a refill leaves the probability used in the zero test unchanged. -/
lemma good_joint [IsProbabilityMeasure ν] (h : FixedLaws P ν w r) :
    ∀ᵐ ω ∂P, ω ∈ good ν r → ω ∈ r.joint := by
  suffices hz : P (good ν r \ r.joint) = 0 by
    rw [ae_iff]
    simp only [not_imp]
    exact hz
  have hm := h.good_meas.diff h.joint_meas
  rw [← h.fill_law.measure_preimage hm.nullMeasurableSet,
    Measure.measure_prod_null (hm.preimage h.fill_law.measurable)]
  apply Eventually.of_forall
  intro ω
  change ν {a | r.fill ω a ∈ good ν r \ r.joint} = 0
  by_cases hz : ν {a | r.fill ω a ∈ r.shell \ r.joint} = 0
  · apply measure_mono_null _ hz
    exact fun a ha => ⟨ha.1.1, ha.2⟩
  · apply measure_mono_null _ (measure_empty (μ := ν))
    intro a ha
    have hb : ν {b | r.fill (r.fill ω a) b ∈ r.shell \ r.joint} = 0 := ha.1.2
    exact (hz (by simpa only [h.overwrite] using hb)).elim

end FixedLaws

end TetrominoDeposition.Ordered

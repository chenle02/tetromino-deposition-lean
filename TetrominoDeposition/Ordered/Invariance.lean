module

public import TetrominoDeposition.Ordered.Refill

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
  {P : Measure Ω} {ν : Measure F} {w : Weights Ω} {r s : Radius Ω F}

namespace FixedLaws

lemma joint_swap (h : FixedLaws P ν w r) (ω : Ω) :
    r.swap ω ∈ r.joint ↔ ω ∈ r.joint := by
  constructor
  · intro hJ i
    simpa using (h.permute ω (!i)).mp (hJ (!i))
  · exact fun hJ i => (h.permute ω i).mpr (hJ (!i))

lemma good_swap (h : FixedLaws P ν w r) (ω : Ω) :
    r.swap ω ∈ good ν r ↔ ω ∈ good ν r := by
  let bad (x : Ω) := {a | r.fill x a ∈ r.shell \ r.joint}
  have hm : MeasurableSet (bad (r.swap ω)) :=
    (h.shell_meas.diff h.joint_meas).preimage
      (h.fill_law.measurable.comp measurable_prodMk_left)
  have he : r.flip ⁻¹' bad (r.swap ω) = bad ω := by
    ext a
    simp only [bad, mem_preimage, mem_ofPred_eq, h.commute, Set.mem_sdiff,
      h.shell_swap, h.joint_swap]
  change (_ ∧ ν (bad (r.swap ω)) = 0) ↔ (_ ∧ ν (bad ω) = 0)
  rw [← h.flip_law.measure_preimage hm.nullMeasurableSet, he, h.shell_swap]

lemma good_weights [IsProbabilityMeasure ν] (h : FixedLaws P ν w r) :
    ∀ᵐ ω ∂P, ω ∈ good ν r → ∀ k, w (r.swap ω) k = w ω (!k) := by
  filter_upwards [h.original, h.swap_law.quasiMeasurePreserving.ae h.original,
    h.assign, h.agree, h.good_joint] with ω ho hs hp hw hj
  intro hg k
  rw [← hs k, hp, ← ho]
  cases k
  · exact hw (hj hg) true
  · exact (hw (hj hg) false).symm

end FixedLaws

omit [MeasurableSpace Ω] in
lemma Nested.good_swap (h : Nested r s) (ν : Measure F) (ω : Ω) :
    s.swap ω ∈ good ν r ↔ ω ∈ good ν r := by
  simp only [good, mem_inter_iff, mem_ofPred_eq, h.1, h.2]


end TetrominoDeposition.Ordered

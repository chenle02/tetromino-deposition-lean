module

public import TetrominoDeposition.Ordered.Selection

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
  {P : Measure Ω} {ν : Measure F} {w : Weights Ω} {r s : Radius Ω F}

/-- Glue two deterministic maps along a measurable event that both preserve. -/
lemma preserve_cases {a b : Ω → Ω} {E : Set Ω} (hm : MeasurableSet E)
    (ha : MeasurePreserving a P P) (hb : MeasurePreserving b P P)
    (ia : ∀ ω, a ω ∈ E ↔ ω ∈ E) (ib : ∀ ω, b ω ∈ E ↔ ω ∈ E) :
    MeasurePreserving (fun ω => if ω ∈ E then a ω else b ω) P P := by
  have m : Measurable (fun ω => if ω ∈ E then a ω else b ω) :=
    ha.measurable.piecewise hm hb.measurable
  refine ⟨m, ?_⟩
  ext S hS
  rw [Measure.map_apply m hS, ← measure_inter_add_sdiff _ hm]
  have l : ((fun ω => if ω ∈ E then a ω else b ω) ⁻¹' S) ∩ E = a ⁻¹' (S ∩ E) := by
    ext ω
    by_cases h : ω ∈ E <;> simp [h, ia]
  have r : ((fun ω => if ω ∈ E then a ω else b ω) ⁻¹' S) \ E = b ⁻¹' (S \ E) := by
    ext ω
    by_cases h : ω ∈ E <;> simp [h, ib]
  rw [l, r, ha.measure_preimage (hS.inter hm).nullMeasurableSet,
    hb.measure_preimage (hS.diff hm).nullMeasurableSet, measure_inter_add_sdiff _ hm]

variable {rs : List (Radius Ω F)} [IsProbabilityMeasure ν]

lemma exchange_law (h : ∀ r ∈ rs, FixedLaws P ν w r) (hn : rs.Pairwise Nested) :
    MeasurePreserving (exchange ν rs) P P := by
  induction rs with
  | nil => exact MeasurePreserving.id P
  | cons r rs ih =>
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp hn
    obtain ⟨hr, hs⟩ := List.forall_mem_cons.mp h
    rw [funext (exchange_cons ν r rs)]
    exact preserve_cases hr.good_meas hr.swap_law (ih hs ht) hr.good_swap (tail_preserves ν hp)

lemma stopped_meas (h : ∀ r ∈ rs, FixedLaws P ν w r) : MeasurableSet (stopped ν rs) := by
  induction rs with
  | nil => simp [stopped, first]
  | cons r rs ih =>
    obtain ⟨hr, hs⟩ := List.forall_mem_cons.mp h
    have he : stopped ν (r :: rs) = good ν r ∪ stopped ν rs := by
      ext ω
      by_cases hg : ω ∈ good ν r <;> simp [stopped, first, hg]
    rw [he]
    exact hr.good_meas.union (ih hs)

end TetrominoDeposition.Ordered

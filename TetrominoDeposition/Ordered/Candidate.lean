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

variable {r : Radius Ω F} {d : Attempt Ω A}

/-- The success event may be chosen independently for each fixed input.
Only the measurable pass event is used in the changed law. -/
lemma AttemptLaws.passing (h : AttemptLaws P ν ρ w U C q r d) (hq : 0 < q)
    {x : Ω} (hx : x ∈ U) (hc : x ∈ d.candidate ρ q r) :
    x ∈ r.shell ∩ d.exterior ν ρ q r := by
  obtain ⟨⟨⟨hs, ho⟩, hg, hl⟩, hr⟩ := hc
  refine ⟨hs, ⟨ho, hg⟩, ?_⟩
  obtain ⟨H, _, hp, hm⟩ := h.matching x hx hs ho hr
  let leak := {a | d.output (x,a) ∉ d.guard}
  have hi : H ⊆ {a | (x,a) ∈ d.pass ν r} ∪ leak := by
    intro a ha
    by_cases hga : d.output (x,a) ∈ d.guard
    · obtain ⟨har, hj⟩ := hm a ha
      refine Or.inl ⟨?_, hga, har⟩
      rw [ae_iff] at hj
      simp only [not_imp] at hj
      exact hj
    · exact Or.inr hga
  apply ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := q))
  rw [← ENNReal.ofReal_add hq.le hq.le, ← two_mul]
  exact hp.trans ((measure_mono hi).trans ((measure_union_le _ _).trans (add_le_add le_rfl hl)))

end TetrominoDeposition.Ordered

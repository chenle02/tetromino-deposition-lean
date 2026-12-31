/-
Le Chen. Changes of a chosen ramp under row replacement. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripReplacementFailure
public import TetrominoDeposition.Cell.StripReplacementCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

open StripReplacement

theorem stripReplacement : StripReplacement := by
  intro α ρ _ hc T a l v hv _ht u b m z q M R π C S P D F Φ h X G Q Δ
  have hh (A : Set ℤ) : Measurable (Δ A) ∧ MemLp (Δ A) 2 Q ∧
      excessMoments Q (Δ A) M R π C S := by
    obtain ⟨hm,h₂,hL⟩ := law hc hv T a A u b m z q
    refine ⟨hm,h₂,same_excess hL ?_⟩
    let J := changed a l v A
    have hj := pull_marked hc (changed_mp hc hv a A)
    have ht := h (frames ∘ J) (flags ∘ J) hj
    simp only [comp_apply, ← tape_eq] at ht
    exact (ht (Eventually.of_forall (clips T a l v A))).2.1
  refine ⟨hh,?_⟩
  intro j i W K ν r hi hj ha _hw _hr hr ⟨H,hk⟩ E hm hb Y
  have hp := failure hc hi hj ha hr hk hm (u := u) hb b m z q
  obtain ⟨hy,h₂,hx⟩ := hh (retainedRows W K)
  exact ⟨hp,cost hy h₂ hx hp⟩

end TetrominoDeposition.Cell

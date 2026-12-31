/-
Le Chen. The measurable parent test and its error on an arbitrary event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripFlagReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

open StripFlag

theorem stripFlag : StripFlag := by
  intro α ρ _ hc t s F b m z q hF I
  let Y := hF.mk (F ∘ tape)
  have he : flag ρ t s Y b m z q =ᵐ[ρ] I :=
    agrees hc t s F hF.ae_eq_mk b m z q
  refine ⟨_, StripFlag.measurable hc t s hF.measurable_mk b m z q,
    parent_flag_values ρ (fun p => Y (refresh t s p.1 p.2)) b m z q, he, ?_,
    fun h l hs => unchanged ρ t s h l hs Y b m z q⟩
  intro A
  apply measureReal_congr
  filter_upwards [he] with f hf
  change (flag ρ t s Y b m z q f = 1 ∧ f ∉ A) ↔ (I f = 1 ∧ f ∉ A)
  rw [hf]

end TetrominoDeposition.Cell

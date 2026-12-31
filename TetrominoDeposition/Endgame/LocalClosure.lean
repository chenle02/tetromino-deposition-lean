/-
Le Chen. Restriction of the paths, conditional on the line inputs. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalWide
public import TetrominoDeposition.Endgame.LocalReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

/-- The conditional version of Lemma L:tt-local. -/
theorem conditionalLocal.{u} : ConditionalLocal.{u} := by
  intro α _ S _ P _ D hc _ hsc hp hf μ _ ho
  obtain ⟨A,hA,ht⟩ := hsc
  have he := safe_cost hc hA ht hp hf ho
  exact ⟨fun _ hq => gain_moments hc hA he hq,
    fun _ hM => start_tail hA he hM,
    fun _ _ _ _ h ε q M => wide_loss hc hA he h ε q M⟩

end TetrominoDeposition.Endgame

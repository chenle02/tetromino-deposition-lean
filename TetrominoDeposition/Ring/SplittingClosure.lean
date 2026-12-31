/-
Le Chen. Splitting any set of pairs in a fixed outside schedule. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PairClosure
public import TetrominoDeposition.Ring.SlotCompare
public import TetrominoDeposition.Ring.ProgramMean
public import TetrominoDeposition.Ring.ClockRateClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

attribute [local instance] programSpace programSingleton

theorem ringSplitting.{u} : RingSplitting.{u} := by
  refine ⟨pairInsertion,splitClocks.{u},?_⟩
  intro L _ μ _ T A D hD v hv f g s θ η hθη S _ P _ N B U h S' _ Q _ N' B' U' h' F
  obtain ⟨me,he⟩ := program_probability h T A D v f g s
  obtain ⟨me',he'⟩ := program_probability h' T A D v f g s
  refine ⟨me,me',?_⟩
  have hp : IdentDistrib (fixedProgram T D ∘ N) (fixedProgram T D ∘ N') P Q :=
    (total_identDistrib (2*L) h.1.1 h'.1.1).comp (program_meas T D)
  have hf (a : Mark) (ha : μ {a} ≠ 0) : 5 ≤ L ∨ (3 ≤ L ∧ isCell a) := by
    rcases hv with hL|hc
    · exact Or.inl hL.1
    · exact Or.inr ⟨hc.1,hc.2.1 a ha⟩
  let R := Q.map (fixedProgram T D ∘ N')
  have : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable_snd).mpr inferInstance
  have hy := (choices_law h).2.1
  have hy' := (choices_law h').2.1
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change P.real _ ≤ Q.real _
  rw [he,he',hp.map_eq]
  refine integral_mono (program_integrable hy.1 A (prize v f g s) (prize_bounds v f g s) R)
    (program_integrable hy'.1 A (prize v f g s) (prize_bounds v f g s) R) fun p => ?_
  simpa only [List.nil_append] using
    program_mono hθη hD.1 hf pairInsertion v f g s p [] hy hy'

end TetrominoDeposition.Ring

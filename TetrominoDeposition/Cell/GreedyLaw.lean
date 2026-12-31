/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.BackBlock
public import TetrominoDeposition.Cell.GreedyGain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]

theorem block_law (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) (T : Time)
    (m : ℕ) (z : ℤ) :
    HasLaw (batch side u T m z ∘ sampleScores N B)
      (draws m (P.map (scoreFromZero N B side u 0 T))) P := by
  have : IsProbabilityMeasure (P.map (scoreFromZero N B side u 0 T)) :=
    (Measure.isProbabilityMeasure_map_iff
      (same_score h side u T 0).aemeasurable_snd).mpr inferInstance
  induction m generalizing z with
  | zero =>
    change HasLaw (fun _ : Ω => (Fin.elim0 : Gains 0)) (draws _ _) P
    refine ⟨aemeasurable_const,?_⟩
    rw [Measure.map_const,measure_univ,one_smul,draws,Measure.pi_of_empty _ Fin.elim0]
  | succ m ih =>
    cases side with
    | output => exact back_step h z rfl ih
    | input => exact front_step h z rfl ih

theorem blockLower.{v} : BlockLower.{v} := by
  refine ⟨fun _ hn hd b side u z =>
    ⟨score_time_mono hn hd b side z u,fun T m => gain_sum hn hd b T side u m z⟩,?_⟩
  exact fun _ _ _ _ _ _ _ _ h side u z T m => block_law h side u T m z

end TetrominoDeposition.Cell

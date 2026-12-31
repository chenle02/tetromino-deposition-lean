/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.BlockHistory
public import TetrominoDeposition.Cell.RestartClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]

def sampleScores (N : Ω → Counts) (B : Ω → Marks) (ω : Ω) : ScoreField :=
  scores (N ω) (B ω)

def beforeScores (a : Time) : ScoreField → ScoreField :=
  historyField a ∘ earlierScores a

lemma before_meas (a : Time) : Measurable (beforeScores a) :=
  (history_meas a).comp (earlier_meas a)

def observe (side : EndFixed) (u : ℝ) (T : Time) (z : ℤ) (X : ScoreField) :=
  X z (initialWindow T) side u

lemma observe_meas (side : EndFixed) (u : ℝ) (T : Time) (z : ℤ) :
    Measurable (observe side u T z) := by unfold observe; fun_prop

lemma field_split (h : Inputs μ P N B) (a : Time) :
    let X := sampleScores N B
    IndepFun (beforeScores a ∘ X) (laterScores a ∘ X) P ∧
      IdentDistrib (laterScores a ∘ X) X P P := by
  obtain ⟨hi,hd⟩ := markedRestart.2 μ Ω P N B h a
  exact ⟨hi.comp ((history_meas a).comp measurable_snd) measurable_snd,hd.comp measurable_snd⟩

omit [IsProbabilityMeasure μ] in
lemma same_score (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) (T : Time) (z : ℤ) :
    IdentDistrib (scoreFromZero N B side u z T) (scoreFromZero N B side u 0 T) P P := by
  have e := (score_field_law h z).comp (observe_meas side u T 0).fst
  simp only [comp_def,observe,shift,zero_add,scores] at e
  exact e

end TetrominoDeposition.Cell

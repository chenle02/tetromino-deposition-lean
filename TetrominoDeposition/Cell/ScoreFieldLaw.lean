/-
Le Chen. Book, Chapter 4. For the two score directions and the tie rule.
-/
module

public import TetrominoDeposition.Cell.SpatialLaw
public import TetrominoDeposition.Cell.ScoreReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

lemma search_event (h : Clocks P N) : ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω) := by
  filter_upwards [(depth_and_good h).2,all_searches h] with ω hn hf
  exact ⟨hn,exactDepth_of_finite hf⟩

theorem score_field_law (h : Inputs μ P N B) (d : ℤ) :
    IdentDistrib (fun ω => shift d (scores (N ω) (B ω))) (fun ω => scores (N ω) (B ω)) P P := by
  have joint := (catalogue_input_shift h d).comp scores_meas
  have h₁ : (readScores ∘ fun ω => (shift d (N ω),shiftMarks d (B ω))) =ᵐ[P]
      fun ω => shift d (scores (N ω) (B ω)) :=
    (search_event h.1).mono fun ω hw => scores_shift hw.1 hw.2 (B ω) d
  have h₂ : (readScores ∘ fun ω => (N ω,B ω)) =ᵐ[P] fun ω => scores (N ω) (B ω) :=
    (search_event h.1).mono fun ω hw => scores_eq hw.1 hw.2 (B ω)
  exact (IdentDistrib.of_ae_eq joint.aemeasurable_fst h₁).symm.trans
    (joint.trans (IdentDistrib.of_ae_eq joint.aemeasurable_snd h₂))

lemma lineScore_ae (h : Inputs μ P N B) (z : ℤ) (w : Window) (side : EndFixed) (u : ℝ) :
    AEMeasurable (fun ω => lineScore (N ω) (B ω) z w side u) P := by
  have hp : Measurable (fun v : ScoreField => (v z w side u).1) :=
    measurable_id.eval.eval.eval.eval.fst
  exact hp.comp_aemeasurable (score_field_law h 0).aemeasurable_snd

end TetrominoDeposition.Cell

/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.BackwardDelivery
public import TetrominoDeposition.Cell.BlockFields
public import TetrominoDeposition.Cell.LaterWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r : ℝ}

def selectedSite (N : Ω → Counts) (M : Ω → Bits) (u d : Time) (y : ℤ) (p : ℝ) (ω : Ω) :=
  y+(observe .output p d y (readScores (resumeAt u (N ω,marks (M ω))))).2

lemma selection_fresh (hc : MarkedClocks α P N M) (u d : Time) (y : ℤ) (p : ℝ) :
    IndepFun (selectedSite N M u d y p) (atCut u ∘ recordOf N (marks ∘ M)) P ∧
    Measurable (selectedSite N M u d y p) := by
  let f : Catalogue → ℤ := fun r => y+(observe .output p d y (readScores r)).2
  have hm : Measurable f := measurable_const.add ((observe_meas .output p d y).snd.comp scores_meas)
  have hi := cell_inputs hc
  exact ⟨(cut_inputs hi u).1.symm.comp hm measurable_id,
    hm.comp ((resume_meas u).comp (record_meas hi))⟩

def laterValue (n : Counts) (b : Marks) (u d : Time) (y : ℤ) (p : ℝ) :=
  (laterScores u (scores n b) y (initialWindow d) .output p).1

lemma later_distribution (hc : MarkedClocks α P N M) (u d : Time) (y : ℤ) (p : ℝ) :
    IdentDistrib (fun ω => laterValue (N ω) (marks (M ω)) u d y p)
      (scoreFromZero N (marks ∘ M) .output p y d) P P :=
  (field_split (cell_inputs hc) u).2.comp (observe_meas .output p d y).fst

end Chord

end TetrominoDeposition.Cell

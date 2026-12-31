/-
Le Chen. The marked future and the two score fields at a deterministic cut. Book, Chapters 2
and 4. This is a deterministic cut, not a stopping time.
-/
module

public import TetrominoDeposition.Cell.ScoreTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Translate the two ends of a window in physical time. -/
def moveWindow (a : Time) (w : Window) : Window :=
  ⟨(a + w.val.1, a + w.val.2), add_le_add_right w.property a⟩

/-- Past counts include the cut. Numbering starts again at the next unused mark. -/
def resumeAt (a : Time) (x : Counts × Marks) : Counts × Marks :=
  (fun i t => x.1 i (a+t) - x.1 i a, fun p => x.2 (p.1,x.1 p.1 a + p.2))

abbrev History (a : Time) :=
  ℤ → {w : Window // w.val.2 ≤ a} → EndFixed → ℝ → ℝ × ℤ

def earlierScores (a : Time) (x : ScoreField) : History a :=
  fun z w => x z w.val

def laterScores (a : Time) (x : ScoreField) : ScoreField :=
  fun z w => x z (moveWindow a w)

/-- Physical windows strictly after the cut, translated back to zero.
The weights and the entire predecessor list are unchanged. -/
def ResumeRoutes (a : Time) (n : Counts) (b : Marks) : Prop :=
  let r := resumeAt a (n,b)
  good r.1 ∧ ∀ (w : Window) (y : ℤ) cs x q,
    Route r.1 r.2 w.val.1 y (Ioc w.val.1 w.val.2) cs x q ↔
    Route n b (a+w.val.1) y (Ioc (a+w.val.1) (a+w.val.2)) cs x q

/-- The past includes launches at a. The future keeps its full joint law,
including the scores and maximizing offsets for the two directions. -/
def MarkedRestart.{u} : Prop :=
  (∀ a, Measurable (resumeAt a) ∧ ∀ n, good n → ∀ b, ResumeRoutes a n b) ∧
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ]
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B → ∀ a : Time,
    let R := fun ω => (N ω,B ω)
    let X := fun ω => scores (N ω) (B ω)
    let past := fun ω => (stopped (N ω) (B ω) a,earlierScores a (X ω))
    let future := fun ω => (resumeAt a (R ω),laterScores a (X ω))
    IndepFun past future P ∧ IdentDistrib future (fun ω => (R ω,X ω)) P P

end TetrominoDeposition.Cell

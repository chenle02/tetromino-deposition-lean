/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.ReadVisits
public import TetrominoDeposition.Cell.RightReading

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D p : ParentHistory} {n : Counts} {C : Parents}
  {u : ℝ} {r v t T : Time} {w : Set Time} {y i j : ℤ} {z : Slot} {l m : List Slot}

abbrev RepeatInput := (ParentHistory × ParentHistory) × Bits

def rightHistory (D : ParentHistory) : ParentHistory :=
  ((fun i => CountingPath.path (D.1.1 i),D.1.2),D.2)

lemma rightHistory_eq (hd : good D.1.1) : rightHistory D = D := by
  have he : (fun i => CountingPath.path (D.1.1 i)) = D.1.1 :=
    funext fun i => funext fun t => right_read (hd.1 i).2.1 (hd.1 i).2.2.1 t
  simp only [rightHistory,he]

lemma lastVisit_meas (r T : Time) (l : List Slot) :
    Measurable fun O => lastVisit O r T l := by
  cases l with
  | nil => exact measurable_const
  | cons z l => exact stamp_measurable measurable_fst.fst T z

def firstCount (r T : Time) (l : List Slot) (i : ℤ) (a : RepeatInput) :=
  (rightHistory a.1.2).1.1 i (lastVisit a.1.1 r T l)

lemma firstCount_meas (r T : Time) (l : List Slot) (i : ℤ) :
    Measurable (firstCount r T l i) :=
  by
    have h : Measurable fun a : RepeatInput => a.1.2.1.1 i := measurable_fst.snd.fst.fst.eval
    exact right_meas.comp (h.prodMk ((lastVisit_meas r T l).comp measurable_fst.fst))

def matchesAt (z : Slot) (j : ℕ) (a : RepeatInput) : Prop :=
  a.1.2.1.2 (z.1,j) = a.1.1.1.2 z ∧ a.1.2.2 (z.1,j) = a.1.1.2 z ∧ a.2 (z.1,j) = true

lemma matches_meas (z : Slot) (j : ℕ) : MeasurableSet {a | matchesAt z j a} :=
  by
    simp only [matchesAt,ofPred_and]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · exact measurableSet_eq_fun measurable_fst.snd.fst.snd.eval measurable_fst.fst.fst.snd.eval
    · exact measurableSet_eq_fun measurable_fst.snd.snd.eval measurable_fst.fst.snd.eval
    · exact measurableSet_eq_fun measurable_snd.eval measurable_const

end TetrominoDeposition.Cell

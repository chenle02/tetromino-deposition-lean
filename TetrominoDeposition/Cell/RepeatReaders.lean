/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.ReadRepeats

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {D : ParentHistory}

def repeatValue (u : ℝ) (r T : Time) (y : ℤ) (a : RepeatInput) :=
  readRepeats r T (readVisits u r T y a.1.1) a

lemma repeatValue_meas (u : ℝ) (r T : Time) (y : ℤ) : Measurable (repeatValue u r T y) := by
  let : MeasurableSpace (List Slot) := ⊤
  let : MeasurableSingletonClass (List Slot) := ⟨fun _ => trivial⟩
  have hm : Measurable (readVisits u r T y) := measurable_to_countable' (readVisits_fiber u r T y)
  have hg : Measurable fun a : List Slot × RepeatInput => readRepeats r T a.1 a.2 :=
    measurable_from_prod_countable_right (readRepeats_meas r T)
  exact hg.comp ((hm.comp measurable_fst.fst).prodMk measurable_id)

lemma repeatValue_eq (hd : good D.1.1) (O : ParentHistory) (X : Bits)
    (u : ℝ) (r T : Time) (y : ℤ) :
    repeatValue u r T y ((O,D),X) = repeats O D X r T (readVisits u r T y O) := by
  simp only [repeatValue,readRepeats,rightHistory_eq hd]

theorem repeatReaders : RepeatReaders := by
  intro u r T _ y
  refine ⟨readVisits u r T y,repeatValue u r T y,readVisits_fiber u r T y,
    repeatValue_meas u r T y,?_⟩
  intro O ho
  exact ⟨readVisits_spec ho u r T y,fun _ hd X => repeatValue_eq hd O X u r T y⟩

end TetrominoDeposition.Cell

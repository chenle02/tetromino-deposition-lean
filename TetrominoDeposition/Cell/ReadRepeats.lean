/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.RepeatTimes

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D p : ParentHistory} {n : Counts} {C : Parents}
  {u : ℝ} {r v t T : Time} {w : Set Time} {y i j : ℤ} {z : Slot} {l m : List Slot}

def blockRead (z : Slot) (f : Finset ℕ) (a : RepeatInput) : ℕ := by
  classical
  exact (f.filter fun j => matchesAt z j a).card

lemma blockRead_meas (z : Slot) (f : Finset ℕ) : Measurable (blockRead z f) := by
  classical
  have he : blockRead z f = fun a => ∑ j ∈ f, if matchesAt z j a then 1 else (0:ℕ) := by
    funext a
    rw [← Finset.sum_filter]
    simp [blockRead]
  rw [he]
  exact Finset.measurable_fun_sum f fun j _ =>
    Measurable.ite (matches_meas z j) measurable_const measurable_const

def readRepeats (r T : Time) (l : List Slot) (a : RepeatInput) :=
  repeats a.1.1 (rightHistory a.1.2) a.2 r T l

lemma readRepeats_meas (r T : Time) (l : List Slot) : Measurable (readRepeats r T l) := by
  induction l with
  | nil => exact measurable_const
  | cons z l ih =>
    have hm : Measurable fun a : (ℕ × ℕ) × RepeatInput =>
        blockRead z (Finset.Ico a.1.1 a.1.2) a.2 :=
      measurable_from_prod_countable_right fun x => blockRead_meas z (Finset.Ico x.1 x.2)
    have he : readRepeats r T (z::l) = fun a =>
        blockRead z (Finset.Ico (firstCount r T l z.1 a) (firstCount r T (z::l) z.1 a)) a +
        readRepeats r T l a := by
      classical
      funext a
      rw [readRepeats, repeats]
      congr 1
      unfold repeatsAt blockRead
      congr 1
      exact Finset.filter_congr fun _ _ => Iff.rfl
    rw [he]
    exact (hm.comp (((firstCount_meas r T l z.1).prodMk
      (firstCount_meas r T (z::l) z.1)).prodMk measurable_id)).add ih

end TetrominoDeposition.Cell

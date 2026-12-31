/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.ConditionalGaps

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D : ParentHistory} {n : Counts} {z : Slot} {l : List Slot}
  {r T v : Time} {i : ℤ} {w : Set Time} {u : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval}

/-- In the conditional calculation every evaluation time is fixed by O.
The raw discarded record can be used without a path regularity premise. -/
def matchTotal (O : ParentHistory) (r T : Time) (l : List Slot)
    (a : ParentHistory × Bits) := repeats O a.1 a.2 r T l

lemma matchTotal_meas (O : ParentHistory) (r T : Time) (l : List Slot) :
    Measurable (matchTotal O r T l) := by
  induction l with
  | nil => exact measurable_const
  | cons z l ih =>
    let f := fun a : ParentHistory × Bits => ((O,a.1),a.2)
    have mf : Measurable f := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    have hm : Measurable fun a : (ℕ × ℕ) × RepeatInput =>
        blockRead z (Finset.Ico a.1.1 a.1.2) a.2 :=
      measurable_from_prod_countable_right fun x => blockRead_meas z (Finset.Ico x.1 x.2)
    have hg (t : Time) : Measurable fun a : ParentHistory × Bits => a.1.1.1 z.1 t :=
      measurable_fst.fst.fst.eval.eval
    have he : matchTotal O r T (z::l) = fun a =>
        blockRead z (Finset.Ico (a.1.1.1 z.1 (lastVisit O r T l))
          (a.1.1.1 z.1 (stamp O.1.1 T z))) (f a) + matchTotal O r T l a := by
      classical
      funext a
      rw [matchTotal,repeats]
      congr 1
      unfold repeatsAt blockRead
      congr 1
      exact Finset.filter_congr fun _ _ => Iff.rfl
    rw [he]
    exact (hm.comp (((hg (lastVisit O r T l)).prodMk (hg (stamp O.1.1 T z))).prodMk mf)).add ih

def gapLaplace (O : ParentHistory) (r T : Time) (l : List Slot) (a : ParentHistory × Bits) :=
  Real.exp (-(matchTotal O r T l a : ℝ))

lemma gapLaplace_meas (O : ParentHistory) (r T : Time) (l : List Slot) :
    Measurable (gapLaplace O r T l) := (measurable_of_countable (fun j : ℕ =>
      Real.exp (-(j:ℝ)))).comp (matchTotal_meas O r T l)

lemma gapLaplace_int (Q : Measure (ParentHistory × Bits)) [IsFiniteMeasure Q]
    (O : ParentHistory) (r T : Time) (l : List Slot) : Integrable (gapLaplace O r T l) Q := by
  refine (integrable_const (1:ℝ)).mono' (gapLaplace_meas O r T l).aestronglyMeasurable ?_
  filter_upwards with a
  rw [Real.norm_eq_abs,gapLaplace,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact neg_nonpos.mpr (Nat.cast_nonneg _)

end TetrominoDeposition.Cell

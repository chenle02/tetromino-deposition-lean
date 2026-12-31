/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.IndexedVisits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D p : ParentHistory} {n : Counts} {C : Parents}
  {u : ℝ} {r v t T : Time} {w : Set Time} {y i j : ℤ} {z : Slot} {l m : List Slot}

variable {S : Type*} [MeasurableSpace S] {N : S → Counts} {F : S → Parents}
  {W : S → Set Time}

lemma indexedVisits_meas (hn : Measurable N) (hf : Measurable F)
    (hw : ∀ y i, MeasurableSet {ω | arrival (N ω) y T i ∈ W ω}) (y : ℤ) (l : List Slot) :
    MeasurableSet {ω | indexedVisits (N ω) (F ω) T (W ω) y l} := by
  induction l generalizing W y with
  | nil => exact test_forall fun j => (index_meas hn hw y j).compl
  | cons z l ih =>
    have ma (y k) := (measurable_arrival y T k).comp hn
    simp only [indexedVisits]
    refine test_exists fun k => ?_
    simp only [ofPred_and]
    refine (index_meas hn hw y k).inter
      ((test_forall fun j => test_imp (index_meas hn hw y j)
        (measurableSet_le (ma y j) (ma y k))).inter ((test_const (z = (y,k))).inter ?_))
    let V := fun ω => W ω ∩ Iio (arrival (N ω) y T k)
    have hv (a b) : MeasurableSet {ω | arrival (N ω) a T b ∈ V ω} :=
      (hw a b).inter (measurableSet_lt (ma a b) (ma y k))
    have he : {ω | indexedVisits (N ω) (F ω) T (V ω) (y+F ω z) l} =
        {ω | ∃ c : ℤ, F ω z = c ∧ indexedVisits (N ω) (F ω) T (V ω) (y+c) l} := by
      ext; simp
    change MeasurableSet {ω | indexedVisits (N ω) (F ω) T (V ω) (y+F ω z) l}
    rw [he]
    exact test_exists fun c => (measurableSet_eq_fun hf.eval measurable_const).inter
      (ih hv (y+c))

def visitEvent (u : ℝ) (r T : Time) (y : ℤ) (p : ParentHistory) :=
  indexedVisits p.1.1 (readChoices 0 T true (parentInputAt u p)) T (Ioc r T) y

lemma visitEvent_meas (u : ℝ) (r T : Time) (y : ℤ) (l : List Slot) :
    MeasurableSet {p | visitEvent u r T y p l} := by
  have hm : Measurable (parentInputAt u) := measurable_fst.fst.prodMk
    (measurable_fst.snd.prodMk (measurable_const.prodMk measurable_snd))
  apply indexedVisits_meas (N:=fun p : ParentHistory => p.1.1)
    (W:=fun _ => Ioc r T) measurable_fst.fst ((readChoices_meas 0 T true).comp hm) _ y l
  exact fun i j => ((measurable_arrival i T j).comp measurable_fst.fst) measurableSet_Ioc

end TetrominoDeposition.Cell

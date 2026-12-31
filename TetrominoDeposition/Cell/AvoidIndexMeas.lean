/-
Le Chen. One maximizing path and avoidance of moving strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AvoidIndex

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {F : ℤ → Set Time} {n : Counts} {b : Bits} {T s t r : Time}
  {y c : ℤ} {top : Bool} {l : List ℤ} {u : ℝ} {X Y : Counts × Bits}

lemma avoid_at_meas (T : Time) (top : Bool) (y : ℤ) (i : ℕ)
    {q : Counts × Bits → Time} (hq : Measurable q) :
    MeasurableSet {x : Counts × Bits | atIndex x.1 T (queryTimes top 0 (q x)) y i} := by
  apply index_meas (W:=fun x => queryTimes top 0 (q x)) measurable_fst
  intro z j
  have ha : Measurable fun x : Counts × Bits => arrival x.1 z T j :=
    (measurable_arrival z T j).comp measurable_fst
  cases top
  · exact (measurableSet_lt measurable_const ha).inter (measurableSet_lt ha hq)
  exact (measurableSet_lt measurable_const ha).inter (measurableSet_le ha hq)

lemma avoid_index_meas (hf : ∀ z, OrdConnected (F z)) (T : Time)
    {q : Counts × Bits → Time} (hq : Measurable q) (top : Bool) (y : ℤ) (l : List ℤ) :
    MeasurableSet {x : Counts × Bits | avoidIndex F x.1 x.2 T top (q x) y l} := by
  induction l generalizing top q y with
  | nil =>
    simp only [avoidIndex]
    exact (clear_test (hf y) measurable_const hq).inter
      (test_forall fun i => (avoid_at_meas T top y i hq).compl)
  | cons c l ih =>
    simp only [avoidIndex]
    have ma (i : ℕ) : Measurable fun x : Counts × Bits => arrival x.1 y T i :=
      (measurable_arrival y T i).comp measurable_fst
    have mb (i : ℕ) : MeasurableSet {x : Counts × Bits | c ∈ readers (cell (x.2 (y,i)))} :=
      (show Measurable (fun x : Counts × Bits => x.2 (y,i)) from measurable_snd.eval)
        (t:={b : Bool | c ∈ readers (cell b)}) (Set.to_countable _).measurableSet
    exact test_exists fun i => (avoid_at_meas T top y i hq).inter
      ((test_forall fun j => test_imp (avoid_at_meas T top y j hq)
        (measurableSet_le (ma j) (ma i))).inter ((mb i).inter
        ((clear_test (hf y) (ma i) hq).inter (ih (ma i) false (y+c)))))

end Chord

end TetrominoDeposition.Cell

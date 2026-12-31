/-
Le Chen. Concatenation of the words in chronological order. Book L:rc-late, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FreshIntervals.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring.Intervals

open Graphical Returns

/-- At a shared cut the launch at that time belongs to the first
interval. No exceptional set of cut times is needed on regular paths. -/
lemma partition (L : ℕ) [NeZero L] {n : Counts} (hn : regular n) (m : Cell.Bits)
    {k : ℕ} (t : Fin (k+1) → Time) (ht : Monotone t) :
    (List.ofFn fun i : Fin k => sliceWord L n m (t i.castSucc) (t i.succ)).flatten =
      sliceWord L n m (t 0) (t (Fin.last k)) := by
  induction k with
  | zero => simp [slice_self]
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons,
      slice_append L hn m (ht (Fin.zero_le (Fin.succ (0 : Fin (k+1))))) (ht (Fin.le_last _))]
    exact congrArg (_ ++ ·) (ih (t ∘ Fin.succ) fun _ _ h => ht (Fin.succ_le_succ_iff.mpr h))

end TetrominoDeposition.Ring.Intervals

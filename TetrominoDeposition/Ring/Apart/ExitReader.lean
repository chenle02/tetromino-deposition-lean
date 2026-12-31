/-
Le Chen. An increasing reader for a winning path with a required visit. Book L:rc-apart,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.EarlyLower.Exact
public import TetrominoDeposition.Ring.PairTransfer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Separation

open Graphical Lift Shortfall Returns Early

variable {L : ℕ}

private lemma extend_wins {v : Visit} {h : ℝ} {u w : List (Letter L)}
    (hs : u.Sublist w) (a : List (Letter L))
    (hw : wins (some v) 0 0 h (a ++ u)) : wins (some v) 0 0 h (a ++ w) := by
  induction hs generalizing a with
  | slnil => exact hw
  | cons b _ ih =>
    simpa only [List.append_assoc,List.singleton_append] using wins_insert b (ih a hw)
  | cons_cons b _ ih =>
    simpa only [List.append_assoc,List.singleton_append] using
      ih (a ++ [b]) (by simpa only [List.append_assoc,List.singleton_append] using hw)

/-- The word witnessing the visit may be any chronological subword.
A stay at an additional launch preserves every visited lift. -/
def escape (L : ℕ) (r : Time) (v : Visit) (h : ℝ) : Set Cell.ClockField :=
  {X | ∃ w : List (Letter L), wins (some v) 0 0 h w.reverse ∧ orders X 0 w r}

lemma escape_meas (L : ℕ) [NeZero L] (r : Time) (v : Visit) (h : ℝ) :
    MeasurableSet (escape L r v h) :=
  test_exists fun w => (test_const _).inter (orders_meas 0 w r)

lemma no_escape_decreasing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : unitInterval) (X : Ω → Cell.ClockField) (L : ℕ) (r : Time) (v : Visit) (h : ℝ) :
    Cell.MonotoneByInsertion P α X false (escape L r v h)ᶜ := by
  intro p _
  refine Eventually.of_forall fun u => Eventually.of_forall fun ω => ?_
  change Cell.insertAt p u.toNNReal (X ω) ∉ escape L r v h → X ω ∉ escape L r v h
  rintro hn ⟨w,hw,ho⟩
  exact hn ⟨w,hw,orders_insert _ _ ho⟩

lemma from_zero (L : ℕ) [NeZero L] {n : Counts} (hn : regular n) (m : Cell.Bits) (r : Time) :
    sliceWord L n m 0 r = word L n m r := by
  have hz : total (sites L n) 0 = 0 := Finset.sum_eq_zero fun i _ => (hn i.val).1
  rw [sliceWord,hz,List.drop_zero]

lemma escape_iff (L : ℕ) [NeZero L] {n : Counts} (hn : regular n) (m : Cell.Bits)
    (r : Time) (v : Visit) (h : ℝ) :
    Cell.fieldOf n m ∈ escape L r v h ↔ onRing L r v h n m := by
  rw [onRing,← from_zero L hn]
  constructor
  · rintro ⟨w,hw,ho⟩
    exact extend_wins (orders_sublist hn ho) [] hw
  · intro hw
    exact ⟨_,by rwa [List.reverse_reverse],orders_full L hn m 0 r⟩

end TetrominoDeposition.Ring.Separation

/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.LabelSlice
public import TetrominoDeposition.Ring.Ranks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {K : Ω → Time → ℕ} {X : Ω → ℕ → Label L} {U V W : List (Label L)}

omit [NeZero L] in
lemma label_histogram (A : ℕ → ZMod L) (B : Bits) (m : ℕ) (i : ZMod L) :
    ((((List.range m).map (labelStream A B)).reverse).filter fun z => z.1 == i).length =
      ((Finset.range m).filter fun k => A k = i).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.reverse_append,Finset.range_add_one,
      Finset.filter_insert]
    by_cases he : A m = i
    · have hn : m ∉ (Finset.range m).filter (fun k => A k = i) := by simp
      rw [ite_eq_left he,Finset.card_insert_of_notMem hn]
      simpa [labelStream,he] using congrArg Nat.succ ih
    · rw [ite_eq_right he]
      simpa [labelStream,he] using ih

lemma segment_histogram (hn : regular n) (B : Bits) (d : ℤ) (t : Time) (i : ZMod L) :
    ((segment d L n B t).filter fun z => z.1 == i).length = n (i.val+d) t := by
  rw [segment,label_histogram]
  exact (Ring.histogram (regular_shift hn d) t i).symm

lemma window_histogram (hn : regular n) (B : Bits) (d : ℤ) (hst : s ≤ t) (i : ZMod L) :
    ((windowWord d L n B s t).filter fun z => z.1 == i).length =
      n (i.val+d) t - n (i.val+d) s := by
  have h := segment_histogram hn B d t i
  have e := split_segment hn B d L hst le_rfl
  dsimp only at e
  rw [split_at_zero hn] at e
  have hz : windowWord d L n B t t = [] := by simp [windowWord]
  rw [hz,List.nil_append] at e
  rw [e,List.filter_append,List.length_append,segment_histogram hn] at h
  omega

end Competition

end TetrominoDeposition.Cell

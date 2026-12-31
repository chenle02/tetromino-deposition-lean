/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.SliceHistogram
public import TetrominoDeposition.Cell.TurnRecord

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {r m i : ℕ} {y j : ℤ} {u b : ℝ}

lemma slice_append (hn : regular n) (B : Bits) (d : ℤ) (L : ℕ) [NeZero L]
    (hst : s ≤ t) (htT : t ≤ T) :
    supplied d L n B T = sliceWord d L n B t T ++ sliceWord d L n B s t ++
      sliceWord d L n B 0 s := by
  unfold supplied sliceWord
  rw [split_segment hn B d L hst htT,List.map_append,List.map_append]

lemma slice_extend (hn : regular n) (B : Bits) (d : ℤ) (L : ℕ) [NeZero L]
    (hst : s ≤ t) :
    sliceWord d L n B 0 t = sliceWord d L n B s t ++ sliceWord d L n B 0 s := by
  have h := slice_append hn B d L hst le_rfl
  have e : sliceWord d L n B t t = [] := by simp [sliceWord,windowWord]
  rw [e,List.nil_append] at h
  rw [sliceWord,split_at_zero hn]
  exact h

def runSize (d : ℤ) (L : ℕ) [NeZero L] (n : Counts) (B : Bits) (t : Time) :=
  (keepOrdinary (sliceWord d L n B 0 t)).length

lemma runSize_extend (hn : regular n) (B : Bits) (d : ℤ) (L : ℕ) [NeZero L]
    (hst : s ≤ t) :
    runSize d L n B t = (keepOrdinary (sliceWord d L n B s t)).length +
      runSize d L n B s := by
  rw [runSize,slice_extend hn B d L hst,keep_add,List.length_append]
  rfl

lemma runSize_sorted (hn : regular n) (B : Bits) (d : ℤ) (L : ℕ) [NeZero L] :
    Monotone (runSize d L n B) := by
  intro s t hst
  rw [runSize_extend hn B d L hst]
  omega

lemma runSize_zero (B : Bits) (d : ℤ) (L : ℕ) [NeZero L] (n : Counts) :
    runSize d L n B 0 = 0 := by simp [runSize,sliceWord,windowWord,keepOrdinary]

end Competition

end TetrominoDeposition.Cell

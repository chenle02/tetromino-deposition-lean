/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.SliceSizes
public import TetrominoDeposition.Cell.LocateSlice
public import TetrominoDeposition.Cell.FirstTransition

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

lemma short_bin (hn : regular n) (B : Bits) (d : ℤ) (L : ℕ) [NeZero L]
    (hst : s ≤ t) (htT : t ≤ T)
    (h : shortTurn y u m (sliceWord d L n B t T)
      (sliceWord d L n B s t) (sliceWord d L n B 0 s)) :
    ∃ A z D, keepOrdinary (supplied d L n B T) = A ++ z::D ∧
      turns y u A z D ∧ runSize d L n B s ≤ D.length ∧ D.length < runSize d L n B t := by
  obtain ⟨A,z,D,he,hg,_⟩ := h
  refine ⟨_,z,_,?_,hg,?_,?_⟩
  · rw [slice_append hn B d L hst htT,keep_add,keep_add,he]
    simp
  · rw [List.length_append]
    exact Nat.le_add_left _ _
  · rw [runSize_extend hn B d L hst,he,List.length_append,List.length_append,
      List.length_cons]
    unfold runSize
    omega

def inSlice (d : ℤ) (L : ℕ) [NeZero L] (y : ℤ) (u : ℝ) (m : ℕ) (T : Time)
    (n : Counts) (B : Bits) (i : ℕ) :=
  let R := sliceWord d L n B
  let f := sliceEnd T
  shortTurn y u m (R (f (i+1)) T) (R (f i) (f (i+1))) (R 0 (f i))

lemma inSlice.unique {a b : ℕ} (hT : 2 ≤ T) (hn : regular n) {B : Bits}
    (ha : a < ⌈(T:ℝ)⌉₊) (hb : b < ⌈(T:ℝ)⌉₊)
    (ga : inSlice d L y u m T n B a) (gb : inSlice d L y u m T n B b) : a = b := by
  obtain ⟨sa,ta,_⟩ := slice_bounds hT ha
  obtain ⟨sb,tb,_⟩ := slice_bounds hT hb
  obtain ⟨A,z,D,he,hg,hl,hr⟩ := short_bin hn B d L sa ta ga
  obtain ⟨A',z',D',he',hg',hl',hr'⟩ := short_bin hn B d L sb tb gb
  obtain ⟨_,_,rfl⟩ := hg.unique hg' (he.symm.trans he')
  exact bin_unique ((runSize_sorted hn B d L).comp (slice_sorted T)) hl hr hl' hr'

end Competition

end TetrominoDeposition.Cell

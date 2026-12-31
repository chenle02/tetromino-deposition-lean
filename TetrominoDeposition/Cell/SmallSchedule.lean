/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.PhysicalSchedule

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {d : ℤ} {L : ℕ} [NeZero L] {p : Race}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {K : Ω → ℕ} {X : Ω → ℕ → Label L}
omit [NeZero L] in
lemma ordinary_sublist (d : ℤ) (w : List (Label L)) :
    keepOrdinary (w.map (decode d)) =
      (w.map (locateLabel d)).filter (fun z => decide (z.1 < d+L-1)) := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    unfold keepOrdinary at *
    by_cases h : z.1.val+1 < L
    · have e : d + (z.1.val : ℤ) < d + L - 1 := by omega
      simp only [List.map_cons,List.filterMap_cons,List.filter_cons,decode,locateLabel,
        ite_eq_left h,Option.map_some,decide_eq_true e,ite_true,ih]
    · have e : ¬ d + (z.1.val : ℤ) < d + L - 1 := by omega
      simp only [List.map_cons,List.filterMap_cons,List.filter_cons,decode,locateLabel,
        ite_eq_right h,Option.map_none,decide_eq_false e,Bool.false_eq_true,ite_false,ih]

lemma shorten {a b : ℤ} {n : Counts} {t : Time} {B : Bits} {w : List Letter}
    (h : readsOn a b n B t w) :
    readsOn a (b-1) n B t (w.filter fun z => decide (z.1 < b-1)) := by
  obtain ⟨J,hJ,rfl⟩ := h
  let f := fun z : Key => decide (z.1 < b-1)
  refine ⟨J.filter f,⟨fun z => ?_,hJ.2.filter f⟩,?_⟩
  · simp only [List.mem_filter,hJ.1,Finset.mem_Ico,f,decide_eq_true_eq]
    omega
  · rw [letters,letters,List.filter_map]
    rfl

end Competition

end TetrominoDeposition.Cell

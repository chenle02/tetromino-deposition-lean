/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.UnseenLabels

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
  {K : Ω → Time → ℕ} {X : Ω → ℕ → Label L} {U V W A D Y : List (Label L)}
  {p : ZMod L → Bool} {i : ZMod L} {C : Set Ω} {h : Time} {c : ℝ}

omit [NeZero L] in
lemma marks_append (α : unitInterval) (A D : List (Label L)) :
    marksProduct α (A ++ D) = marksProduct α A * marksProduct α D := by
  simp [marksProduct]

omit [NeZero L] in
lemma marks_cons (α : unitInterval) (z : Label L) (Y : List (Label L)) :
    marksProduct α (z::Y) = markWeight α z.2 * marksProduct α Y := by
  simp [marksProduct]

omit [NeZero L] in
lemma pair_sum (α : unitInterval) (h : Time) (A D : List (Label L)) (i : ZMod L) :
    listFactor α h (A ++ (i,true)::(i,true)::D) +
      listFactor α h (A ++ (i,false)::(i,true)::D) =
    (h:ℝ)^2 * (α:ℝ) / (((A.length+D.length:ℕ):ℝ)+1) /
      (((A.length+D.length:ℕ):ℝ)+2) * listFactor α h (A ++ D) := by
  have ht : A.length + (D.length+1+1) = A.length + D.length + 1 + 1 := by omega
  simp only [listFactor,marks_append,marks_cons,markWeight,ite_true,Bool.false_eq_true,
    ite_false,List.length_append,List.length_cons,ht]
  generalize A.length + D.length = m
  rw [Nat.factorial_succ,Nat.factorial_succ,pow_succ,pow_succ]
  push_cast
  have hf : (m.factorial:ℝ) ≠ 0 := by positivity
  field_simp
  ring

omit [NeZero L] in
lemma pair_identity (c d : ℝ) (α : unitInterval) (h : Time) (A D : List (Label L))
    (i : ZMod L)
    (e : Real.exp (-(h:ℝ)) * d = c * listFactor α h (A ++ D)) :
    c * listFactor α h (A ++ (i,true)::(i,true)::D) +
      c * listFactor α h (A ++ (i,false)::(i,true)::D) =
    pairFactor α h (A.length+D.length) * d := by
  rw [← mul_add,pair_sum,pairFactor]
  calc
    _ = (h:ℝ)^2 * (α:ℝ) / ((((A.length+D.length:ℕ):ℝ)+1) *
        (((A.length+D.length:ℕ):ℝ)+2)) * (c * listFactor α h (A ++ D)) := by rw [div_div]; ring
    _ = _ := by rw [← e]; ring

end Competition

end TetrominoDeposition.Cell

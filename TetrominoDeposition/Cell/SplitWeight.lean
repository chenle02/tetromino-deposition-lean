/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.CountMerges
public import TetrominoDeposition.Cell.WordWeights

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

def marksProduct (α : unitInterval) (U : List (Label L)) :=
  (U.map fun z => markWeight α z.2).prod

def listFactor (α : unitInterval) (h : Time) (U : List (Label L)) : ℝ :=
  (h:ℝ)^U.length / U.length.factorial * marksProduct α U

omit [NeZero L] in
lemma word_factor (α : unitInterval) (h : Time) (U : List (Label L)) :
    wordMass α h U = Real.exp (-((L:ℝ)*h)) * listFactor α h U := by
  unfold wordMass listFactor marksProduct
  ring

omit [NeZero L] in
lemma split_product (p : Label L → Bool) (U : List (Label L)) (α : unitInterval) :
    marksProduct α U =
      marksProduct α (U.filter p) * marksProduct α (U.filter fun z => !(p z)) := by
  induction U with
  | nil => simp [marksProduct]
  | cons z U ih =>
    have ht (V : List (Label L)) :
        marksProduct α (z::V) = markWeight α z.2 * marksProduct α V := by simp [marksProduct]
    rw [ht,ih]
    cases hp : p z <;> simp [hp,ht,mul_assoc,mul_left_comm]

omit [NeZero L] in
lemma split_factor (p : Label L → Bool)
    (ha : U.filter p = A) (hb : U.filter (fun z => !(p z)) = D) (α : unitInterval) (h : Time) :
    (((A.length+D.length).choose D.length:ℕ):ℝ) * listFactor α h U =
      listFactor α h A * listFactor α h D := by
  have hl := List.length_eq_length_filter_add (l:=U) p
  rw [ha,hb] at hl
  have hc : (((A.length+D.length).choose D.length:ℕ):ℝ) * A.length.factorial *
      D.length.factorial = ((A.length+D.length).factorial:ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial A.length D.length
  unfold listFactor
  rw [hl,split_product p U,ha,hb,pow_add]
  field_simp
  rw [← hc]
  ring

end Competition

end TetrominoDeposition.Cell

/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.WindowSpacingTarget
public import TetrominoDeposition.Cell.LabelAtom
public import Mathlib.Algebra.BigOperators.Fin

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

lemma label_weight (α : unitInterval) (z : Label L) :
    (labelLaw L α).real {z} = markWeight α z.2 / (L:ℝ) := by
  obtain ⟨i,e⟩ := z
  rw [measureReal_def,labelLaw,← singleton_prod_singleton,Measure.prod_prod,uniformOn_univ,
    Measure.count_singleton,ZMod.card,ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_one,
    ENNReal.toReal_natCast,← measureReal_def]
  cases e
  · rw [bernoulliMeasure_real_apply_singleton_right _ (by decide)]
    simp [markWeight,div_eq_mul_inv,mul_comm]
  · rw [bernoulliMeasure_real_apply_singleton_left _ (by decide)]
    simp [markWeight,div_eq_mul_inv,mul_comm]

def labelWeight (α : unitInterval) (U : List (Label L)) : ℝ :=
  (U.map fun z => (labelLaw L α).real {z}).prod

lemma labelWeight.append (α : unitInterval) (U V : List (Label L)) :
    labelWeight α (U ++ V) = labelWeight α U * labelWeight α V := by
  simp [labelWeight]

lemma labelWeight.reverse (α : unitInterval) (U : List (Label L)) :
    labelWeight α U.reverse = labelWeight α U := by
  simp [labelWeight]

lemma labelWeight.value (α : unitInterval) (U : List (Label L)) :
    labelWeight α U =
      (U.map fun z => markWeight α z.2).prod / (L:ℝ)^U.length := by
  induction U with
  | nil => simp [labelWeight]
  | cons z U ih =>
    rw [show labelWeight α (z::U) = (labelLaw L α).real {z} * labelWeight α U by
      simp [labelWeight],ih,label_weight]
    rw [List.length_cons,pow_succ,List.map_cons,List.prod_cons,div_mul_div_comm,mul_comm (L:ℝ)]

lemma word_mass_factor (α : unitInterval) (s : Time) (U : List (Label L)) :
    (poissonMeasure (L*s)).real {U.length} * labelWeight α U = wordMass α s U := by
  have hL : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [poissonMeasure_real_singleton,labelWeight.value,wordMass,NNReal.coe_mul,
    NNReal.coe_natCast,mul_pow]
  field_simp

end Competition

end TetrominoDeposition.Cell

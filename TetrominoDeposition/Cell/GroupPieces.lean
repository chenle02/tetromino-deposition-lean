/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ChildInduction

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

variable (hc : MarkedClocks α ρ frames flags)

lemma fine_group (l : Time) (n j : ℕ) (X : FilmL ρ) :
    (∑ i ∈ Finset.range j, fineLoss hc ((i:Time)*((n:Time)*l)) l n X) =
      fineLoss hc 0 l (j*n) X := by
  induction j with
  | zero => simp [fineLoss]
  | succ j ih =>
    rw [Finset.sum_range_succ,ih,Nat.succ_mul]
    unfold fineLoss
    rw [Finset.sum_range_add]
    simp only [zero_add,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc]

lemma count_group (hl : (n:Time)*l = s) (j : ℕ) (X : FilmL ρ) :
    2*fineLoss hc 0 s j X ≤ fineLoss hc 0 l (j*n) X+
      ∑ i ∈ Finset.range j, soloLoss hc ((i:Time)*s) l n X := by
  subst s
  rw [← fine_group hc l n j X]
  conv_lhs => rw [fineLoss,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [zero_add]
  exact count_solo hc _ _ _ _

end Chord

end TetrominoDeposition.Cell

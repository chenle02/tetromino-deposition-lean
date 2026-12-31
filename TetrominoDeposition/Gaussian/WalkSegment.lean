/-
Le Chen. Variance of a sum of independent walk increments. Book, Chapter 16. The comparison
follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.WalkClosure
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

lemma walk_segment_sum (Y : Profile ℝ) (x y : ℤ) (h : x ≤ y) :
    (∑ i ∈ Finset.Ico x y, stepRecord Y i) = Y y - Y x := by
  obtain ⟨d, rfl⟩ := Int.le.dest h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ, ← add_assoc]
    have he : Finset.Ico x (x+d+1) = insert (x+d) (Finset.Ico x (x+d)) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert Finset.right_notMem_Ico, ih (by omega)]
    unfold stepRecord
    abel

private lemma walk_sum_law {ν : Law} [IsProbabilityMeasure ν] {D : ℝ≥0}
    (hw : Walk ν D) (s : Finset ℤ) :
    HasLaw (∑ i ∈ s, fun Y : Profile ℝ => Y (i+1) - Y i) (gaussianReal 0 (s.card * D)) ν := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, gaussianReal_zero_var]
    exact ⟨measurable_const.aemeasurable, by
      change ν.map (fun _ => (0:ℝ)) = _
      simp [Measure.map_const]⟩
  | @insert i s hi ih =>
    have hi' := hw.2.1.indepFun_finsetSum_of_notMem
      (fun j => (measurable_pi_apply (j+1)).sub (measurable_pi_apply j)) hi
    have he := gaussianReal_add_gaussianReal_of_indepFun hi' ih (hw.2.2 i)
    rw [Finset.sum_insert hi, add_comm, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    exact ⟨ih.aemeasurable.add (hw.2.2 i).aemeasurable, by simpa only [add_zero] using he⟩

lemma walk_segment_law {ν : Law} [IsProbabilityMeasure ν] {D : ℝ≥0}
    (hw : Walk ν D) (x : ℤ) (d : ℕ) :
    HasLaw (fun Y : Profile ℝ => Y (x+d) - Y x) (gaussianReal 0 (d * D)) ν := by
  have he : (∑ i ∈ Finset.Ico x (x+d), fun Y : Profile ℝ => Y (i+1) - Y i) =
      (fun Y : Profile ℝ => Y (x+d) - Y x) := by
    funext Y
    rw [Finset.sum_apply]
    exact walk_segment_sum Y x _ (by omega)
  have hs := walk_sum_law hw (Finset.Ico x (x+d))
  simpa only [he, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast] using hs

end TetrominoDeposition.Gaussian

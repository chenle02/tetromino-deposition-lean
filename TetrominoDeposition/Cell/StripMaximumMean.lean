/-
Le Chen. Expected maximum length of a marked strip list. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMaximumLength

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripMaximum

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n K L : ℕ} {M : Fin n → ℤ → Set Ω}

/-- A single exceptional union suffices. No closure under taking
shorter lists is needed. -/
lemma expected (hm : ∀ j < n, NullMeasurableSet (markedList M j K L) P)
    {t q : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q)
    (h : ∀ j < n, t ≤ (j:ℝ)+1 → P.real (markedList M j K L) ≤ q) :
    (∫ ω, (markLength M K L ω:ℝ) ∂P) ≤ t + (n:ℝ) * q * n := by
  let J := (Finset.range n).filter fun j : ℕ => t ≤ (j:ℝ)+1
  let U := ⋃ j ∈ J, markedList M j K L
  have hu : NullMeasurableSet U P := NullMeasurableSet.biUnion J.countable_toSet
    (fun j hj => hm j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
  have hub : P.real U ≤ n*q := by
    refine (measureReal_biUnion_finset_le J (fun j => markedList M j K L)).trans ?_
    calc
      _ ≤ ∑ _j ∈ J, q := Finset.sum_le_sum fun j hj =>
        h j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) (Finset.mem_filter.mp hj).2
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          ((Finset.card_filter_le _ _).trans_eq (Finset.card_range n))) hq
  have hy : (∫ ω, (markLength M K L ω:ℝ) ∂P) ≤
      ∫ ω, t + U.indicator (fun _ => (n:ℝ)) ω ∂P := by
    refine integral_mono (integrable hm)
      ((integrable_const t).add ((integrable_const (n:ℝ)).indicator₀ hu)) ?_
    intro ω
    dsimp only
    by_cases hω : ω ∈ U
    · rw [indicator_of_mem hω]
      exact (Nat.cast_le.mpr (length_le M K L ω)).trans (le_add_of_nonneg_left ht)
    rw [indicator_of_notMem hω,add_zero]
    refine (Nat.le_floor_iff ht).mp (Finset.sup_le ?_)
    intro j hj
    by_cases he : ω ∈ markedList M j K L
    · rw [indicator_of_mem he]
      apply (Nat.le_floor_iff ht).mpr
      rw [Nat.cast_add,Nat.cast_one]
      exact le_of_not_gt fun h' => hω (mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,h'.le⟩,he⟩)
    · rw [indicator_of_notMem he]
      exact Nat.zero_le _
  rw [integral_add (integrable_const t) ((integrable_const (n:ℝ)).indicator₀ hu),
    integral_indicator₀ hu,setIntegral_const,smul_eq_mul,integral_const,probReal_univ,one_smul] at hy
  exact hy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hub (Nat.cast_nonneg _)))

end StripMaximum

end TetrominoDeposition.Cell

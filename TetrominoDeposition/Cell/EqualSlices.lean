/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.GridGainTarget
public import Mathlib.Algebra.Order.Floor.Ring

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

lemma slice_count (hT : 2 ≤ T) : 0 < ⌈(T:ℝ)⌉₊ := by
  apply Nat.ceil_pos.mpr
  exact_mod_cast (show (0:Time) < T from (by norm_num : (0:Time) < 2).trans_le hT)

lemma slice_width (hT : 2 ≤ T) :
    (1 / 2 : ℝ) ≤ (sliceWidth T : ℝ) ∧ sliceWidth T ≤ 1 := by
  have hn : 0 < (⌈(T:ℝ)⌉₊ : ℝ) := by exact_mod_cast slice_count hT
  have ht : 2 ≤ (T:ℝ) := by exact_mod_cast hT
  have h : sliceWidth T ≤ 1 ↔ (sliceWidth T : ℝ) ≤ (1 : Time) := NNReal.coe_le_coe.symm
  rw [h,sliceWidth,NNReal.coe_div,NNReal.coe_natCast,
    NNReal.coe_one]
  exact ⟨(le_div_iff₀ hn).mpr (by linarith [Nat.ceil_lt_add_one (show 0 ≤ (T:ℝ) from T.2)]),
    (div_le_one hn).mpr (Nat.le_ceil _)⟩

lemma slice_sorted (T : Time) : Monotone (sliceEnd T) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) bot_le

lemma slice_zero (T : Time) : sliceEnd T 0 = 0 := by simp [sliceEnd]

lemma slice_last (hT : 2 ≤ T) : sliceEnd T ⌈(T:ℝ)⌉₊ = T := by
  have hn : 0 < (⌈(T:ℝ)⌉₊ : Time) := by exact_mod_cast slice_count hT
  rw [sliceEnd,sliceWidth,mul_div_cancel₀ _ hn.ne']

lemma slice_bounds (hT : 2 ≤ T) (hi : i < ⌈(T:ℝ)⌉₊) :
    sliceEnd T i ≤ sliceEnd T (i+1) ∧ sliceEnd T (i+1) ≤ T ∧
    sliceEnd T (i+1) - sliceEnd T i = sliceWidth T := by
  refine ⟨slice_sorted T (Nat.le_succ _), (slice_sorted T hi).trans_eq (slice_last hT),?_⟩
  rw [sliceEnd,sliceEnd,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_tsub_cancel_left]

end Competition

end TetrominoDeposition.Cell

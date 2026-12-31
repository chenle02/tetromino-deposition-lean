/-
Le Chen. Proof: one bound for all tests of the levels j ≤ J, with 2^j
grid ages at the level j and all bins k. The threshold n + j + log (2 + |k|) pays for the
numbers of ages and bins. The tests need not be measurable.
-/
module

public import TetrominoDeposition.Mix.PathPiece
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.PathMotion

open Ages (Diagram)

/-- The sum of the bins. -/
def binSum : ℝ := ∑' k : ℤ, 1 / (2 + |(k:ℝ)|) ^ 2

lemma bin_summable : Summable fun k : ℤ => 1 / (2 + |(k:ℝ)|) ^ 2 := by
  refine Summable.of_norm_bounded_eventually (g := fun k : ℤ => 1 / |(k:ℝ)| ^ (2:ℕ)) ?_ ?_
  · simpa only [sq_abs] using Real.summable_one_div_int_pow.2 one_lt_two
  · filter_upwards [(finite_singleton (0:ℤ)).compl_mem_cofinite] with k hk
    have hk' : 0 < |(k:ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hk)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    linarith

lemma binSum_nonneg : 0 ≤ binSum := tsum_nonneg fun _ => by positivity

/-- The threshold of the bin k at the level j. -/
def height (n : ℝ) (j : ℕ) (k : ℤ) : ℝ := n + j + Real.log (2 + |(k:ℝ)|)

lemma height_pos {n : ℝ} (hn : 0 ≤ n) (j : ℕ) (k : ℤ) : 0 < height n j k := by
  have : 0 < Real.log (2 + |(k:ℝ)|) := Real.log_pos (by linarith [abs_nonneg (k:ℝ)])
  unfold height
  positivity

lemma exp_height (n : ℝ) (j : ℕ) (k : ℤ) :
    Real.exp (-(2 * height n j k)) =
      Real.exp (-(2*n)) * Real.exp (-2) ^ j * (1 / (2 + |(k:ℝ)|) ^ 2) := by
  have h : 0 < 2 + |(k:ℝ)| := by positivity
  rw [← Real.exp_natCast_mul, show (1:ℝ) / (2 + |(k:ℝ)|) ^ 2 =
    Real.exp (-(2 * Real.log (2 + |(k:ℝ)|))) by
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log h, one_div, sq],
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold height
  ring

/-- The tests of all levels, grid ages and bins fail together with probability at most
2 S C exp(-2n). -/
theorem grid_union {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {C n : ℝ} (hC : 0 ≤ C) (J : ℕ) (E : ℕ → ℕ → ℤ → Set Ω)
    (h : ∀ j ≤ J, ∀ m < 2 ^ j, ∀ k, P.real (E j m k) ≤ C * Real.exp (-(2 * height n j k))) :
    P.real {ω | ∃ j ≤ J, ∃ m < 2 ^ j, ∃ k, ω ∈ E j m k} ≤
      2 * binSum * C * Real.exp (-(2*n)) := by
  have hb : ∀ j ≤ J, ∀ m < 2 ^ j, P (⋃ k, E j m k) ≤
      ENNReal.ofReal (C * Real.exp (-(2*n)) * Real.exp (-2) ^ j * binSum) := by
    intro j hj m hm
    refine (measure_iUnion_le _).trans ?_
    rw [binSum, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (bin_summable.mul_left _)]
    refine tsum_le_tsum fun k => ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((h j hj m hm k).trans_eq ?_)
    rw [exp_height]
    ring
  have hs : {ω | ∃ j ≤ J, ∃ m < 2 ^ j, ∃ k, ω ∈ E j m k} =
      ⋃ j ∈ Finset.range (J+1), ⋃ m ∈ Finset.range (2 ^ j), ⋃ k, E j m k := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, exists_prop]
  have hS := binSum_nonneg
  have h2 : 2 * Real.exp (-2) ≤ 1/2 := by
    have h₁ := Real.exp_neg_one_lt_d9
    have h₂ := Real.exp_pos (-1)
    rw [show (-2:ℝ) = -1 + -1 by norm_num, Real.exp_add]
    nlinarith
  have hg : ∑ j ∈ Finset.range (J+1), (2 * Real.exp (-2)) ^ j ≤ 2 := by
    calc _ ≤ ∑ j ∈ Finset.range (J+1), (1/2:ℝ) ^ j :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) h2 j
      _ ≤ ∑' j : ℕ, (1/2:ℝ) ^ j :=
          summable_geometric_two.sum_le_tsum _ fun _ _ => by positivity
      _ = 2 := tsum_geometric_two
  have hP : P {ω | ∃ j ≤ J, ∃ m < 2 ^ j, ∃ k, ω ∈ E j m k} ≤
      ENNReal.ofReal (2 * binSum * C * Real.exp (-(2*n))) := by
    rw [hs]
    calc _ ≤ ∑ j ∈ Finset.range (J+1), ∑ m ∈ Finset.range (2 ^ j), P (⋃ k, E j m k) :=
          (measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun j _ => measure_biUnion_finset_le _ _)
      _ ≤ ∑ j ∈ Finset.range (J+1), ∑ _m ∈ Finset.range (2 ^ j),
            ENNReal.ofReal (C * Real.exp (-(2*n)) * Real.exp (-2) ^ j * binSum) :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun m hm =>
            hb j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) m (Finset.mem_range.1 hm)
      _ = ENNReal.ofReal (∑ j ∈ Finset.range (J+1),
            C * Real.exp (-(2*n)) * binSum * (2 * Real.exp (-2)) ^ j) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul, mul_pow]
          congr 1
          push_cast
          ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          calc _ ≤ C * Real.exp (-(2*n)) * binSum * 2 := by gcongr
            _ = _ := by ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hP

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The sites of the bin k of width w at the centre z. -/
def binLo (z w : ℝ) (k : ℤ) : ℤ := ⌈z + k * w⌉

/-- The last site of the bin k. -/
def binHi (z w : ℝ) (k : ℤ) : ℤ := ⌊z + (k + 1) * w⌋

/-- The bin of the site y. -/
def binOf (z w : ℝ) (y : ℤ) : ℤ := ⌊((y:ℝ) - z) / w⌋

lemma mem_bin {z w : ℝ} (hw : 0 < w) (y : ℤ) :
    y ∈ Icc (binLo z w (binOf z w y)) (binHi z w (binOf z w y)) := by
  have h₁ := (le_div_iff₀ hw).1 (Int.floor_le (((y:ℝ) - z) / w))
  have h₂ := (div_lt_iff₀ hw).1 (Int.lt_floor_add_one (((y:ℝ) - z) / w))
  exact ⟨Int.ceil_le.2 (by unfold binOf; linarith), Int.le_floor.2 (by unfold binOf; linarith)⟩

lemma binOf_abs {z w : ℝ} (hw : 0 < w) (y : ℤ) :
    |(binOf z w y : ℝ)| ≤ |(y:ℝ) - z| / w + 1 := by
  have h₁ := Int.floor_le (((y:ℝ) - z) / w)
  have h₂ := Int.lt_floor_add_one (((y:ℝ) - z) / w)
  rw [← abs_of_pos hw, ← abs_div, abs_of_pos hw]
  unfold binOf
  exact abs_le.2 ⟨by linarith [neg_abs_le (((y:ℝ) - z) / w)],
    by linarith [le_abs_self (((y:ℝ) - z) / w)]⟩

/-- The test of the level with the length u and the scale A at the output age b fails. -/
def failsAt (H n z u A b : ℝ) (j : ℕ) (k : ℤ) : Set S :=
  X.excess 0 u (1/A) A 0 b (H * height n j k) (binLo z (A^2) k) (binHi z (A^2) k)

/-- With E:mix-10 the tests of all levels fail with probability at most F exp(-2n). -/
theorem tests_fail {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hD : ∀ s A : ℝ, 1 ≤ s → IsScale X s A → ∀ z : ℝ, 0 < z → ∀ i j : ℤ, i ≤ j →
      (j:ℝ) - i ≤ 2 * A ^ 2 →
        X.law.real (X.excess 0 s (1 / A) A 0 s z i j) ≤ C * Real.exp (-(c * z)))
    {J : ℕ} {u A : ℕ → ℝ} (hu : ∀ j ≤ J, 1 ≤ u j) (hA : ∀ j ≤ J, IsScale X (u j) (A j))
    {n e : ℝ} (hn : 0 ≤ n) (he : 0 ≤ e) (z : ℝ) :
    X.law.real {ω | ∃ j ≤ J, ∃ m < 2 ^ j, ∃ k,
      ω ∈ failsAt X (2/c) n z (u j) (A j) (e + (m + 1 : ℕ) * u j) j k} ≤
        2 * binSum * C * Real.exp (-(2*n)) := by
  have := X.prob
  refine grid_union hC.le J (fun j m k =>
    failsAt X (2/c) n z (u j) (A j) (e + (m + 1 : ℕ) * u j) j k) fun j hj m _ k => ?_
  have hu0 := one_pos.trans_le (hu j hj)
  have hA0 := one_pos.trans_le (hA j hj).1
  have hle : u j ≤ e + (m + 1 : ℕ) * u j := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hu0.le]
  unfold failsAt
  rw [excess_law X hu0.le hle (by positivity)]
  by_cases hij : binLo z (A j ^ 2) k ≤ binHi z (A j ^ 2) k
  · refine (hD (u j) (A j) (hu j hj) (hA j hj) _
      (mul_pos (by positivity) (height_pos hn j k)) _ _ hij ?_).trans_eq ?_
    · have h₁ := Int.le_ceil (z + k * A j ^ 2)
      have h₂ := Int.floor_le (z + (k + 1) * A j ^ 2)
      unfold binLo binHi
      nlinarith [sq_nonneg (A j)]
    · congr 2
      field_simp
  · have : X.excess 0 (u j) (1 / A j) (A j) 0 (u j) (2/c * height n j k)
        (binLo z (A j ^ 2) k) (binHi z (A j ^ 2) k) = ∅ := by
      ext ω
      simp only [Diagram.excess, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨p, -, y, hy, -⟩
      exact hij (hy.1.trans hy.2)
    rw [this, measureReal_empty]
    positivity

end TetrominoDeposition.Mix.PathMotion

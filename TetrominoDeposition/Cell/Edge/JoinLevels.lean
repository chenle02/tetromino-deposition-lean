/-
Le Chen. The edge chord, module 7 (joining), part 3: arithmetic of the levels l_i = r
2^{−i}/(12J), n_i = J(i+1)², the counts of the two choices, and the series used for the
shortfalls. Book, Chapter 14.
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section
noncomputable section

open Finset Filter Topology

namespace TetrominoDeposition.Cell.Edge

/-- Σ_{i<k} (i+1)²/2^i = 12 − 2(k²+4k+6)/2^k; in particular Σ_i n_i l_i = r. -/
lemma sum_sq_div_pow (k : ℕ) :
    ∑ i ∈ range k, ((i : ℝ) + 1) ^ 2 / 2 ^ i = 12 - 2 * ((k : ℝ) ^ 2 + 4 * k + 6) / 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, ih]
    have h : (0 : ℝ) < 2 ^ k := by positivity
    rw [pow_succ]
    push_cast
    field_simp
    ring

lemma sum_inv_sq (k : ℕ) : ∑ i ∈ range k, 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 - 2 / ((k : ℝ) + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have key : 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 / ((k : ℝ) + 1) - 2 / (((k + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

lemma sum_ite_range (a n : ℕ) (A B : ℝ) :
    ∑ j ∈ range n, (if j < a then A else B) = (min a n : ℕ) * A + ((n - min a n : ℕ) : ℝ) * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : n < a
    · have e1 : min a (n + 1) = n + 1 := min_eq_right h
      have e2 : min a n = n := min_eq_right h.le
      simp only [h, ↓reduceIte]; rw [e1, e2]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      push_cast; ring
    · have e1 : min a (n + 1) = a := min_eq_left (by omega)
      have e2 : min a n = a := min_eq_left (by omega)
      simp only [h, ↓reduceIte]; rw [e1, e2, Nat.sub_add_comm (by omega)]
      push_cast; ring

/-- The count of right choices: with means mR > 0 to the right and −mL < 0 to the left, the
mean of the block lies below d by at most mR + mL. -/
lemma count_mean {mR mL d : ℝ} (hR : 0 < mR) (hL : 0 < mL) {n : ℕ}
    (h1 : -(n * mL) ≤ d) (h2 : d ≤ n * mR) :
    let a := ⌊(d + n * mL) / (mR + mL)⌋₊
    a ≤ n ∧ 0 ≤ d - (a * mR - ((n - a : ℕ) : ℝ) * mL) ∧
      d - (a * mR - ((n - a : ℕ) : ℝ) * mL) ≤ mR + mL := by
  intro a
  have hs : 0 < mR + mL := by linarith
  have hu0 : 0 ≤ (d + n * mL) / (mR + mL) := div_nonneg (by linarith) hs.le
  have hun : (d + n * mL) / (mR + mL) ≤ n := by
    rw [div_le_iff₀ hs]; nlinarith
  have ha : a ≤ n := by
    have := Nat.floor_le_floor (R := ℝ) hun
    rwa [Nat.floor_natCast] at this
  have hfl : (a : ℝ) ≤ (d + n * mL) / (mR + mL) := Nat.floor_le hu0
  have hfl2 : (d + n * mL) / (mR + mL) < a + 1 := Nat.lt_floor_add_one _
  have e : d - (a * mR - ((n - a : ℕ) : ℝ) * mL) = (d + n * mL) - a * (mR + mL) := by
    rw [Nat.cast_sub ha]; ring
  refine ⟨ha, ?_, ?_⟩
  · rw [e]; rw [le_div_iff₀ hs] at hfl; linarith
  · rw [e]; rw [div_lt_iff₀ hs] at hfl2; nlinarith

/-- (m+3)² is at most a constant times (2^{1/16})^m. -/
lemma poly_le_exp : ∃ A : ℝ, 0 < A ∧ ∀ m : ℕ,
    ((m : ℝ) + 3) ^ 2 ≤ A * ((2 : ℝ) ^ (1 / 16 : ℝ)) ^ m := by
  set c : ℝ := (2 : ℝ) ^ (1 / 16 : ℝ)
  have hc : 1 < c := Real.one_lt_rpow (by norm_num) (by norm_num)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 hc
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  refine ⟨16 * max B 0 + 9, by positivity, fun m => ?_⟩
  have hcm : 1 ≤ c ^ m := one_le_pow₀ hc.le
  have hcm0 : 0 < c ^ m := by positivity
  have h1 : (m : ℝ) ^ 2 / c ^ m ≤ max B 0 := (hB ⟨m, rfl⟩).trans (le_max_left _ _)
  have h2 : (m : ℝ) ^ 2 ≤ max B 0 * c ^ m := by rwa [div_le_iff₀ hcm0] at h1
  have h3 : ((m : ℝ) + 3) ^ 2 ≤ 16 * (m : ℝ) ^ 2 + 9 := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; norm_num
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
  have h4 : (0 : ℝ) ≤ max B 0 := le_max_right _ _
  nlinarith

/-- The series Σ (i+1)² q^i with q = (1/2)^{1/16} has bounded partial sums. -/
lemma geom_sq_bound : ∃ S : ℝ, 0 ≤ S ∧ ∀ k : ℕ,
    ∑ i ∈ range k, ((i : ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ i ≤ S := by
  set q : ℝ := (1 / 2 : ℝ) ^ (1 / 16 : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hn : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have s2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have s0 := summable_geometric_of_lt_one hq0 hq1
  suffices H : ∃ S : ℝ, ∀ k : ℕ, ∑ i ∈ range k, ((i : ℝ) + 1) ^ 2 * q ^ i ≤ S by
    obtain ⟨S, hS⟩ := H
    exact ⟨S, by simpa using hS 0, hS⟩
  refine ⟨4 * ∑' i : ℕ, (i : ℝ) ^ 2 * q ^ i + ∑' i : ℕ, q ^ i, fun k => ?_⟩
  have hle : ∀ i : ℕ, ((i : ℝ) + 1) ^ 2 * q ^ i ≤ 4 * ((i : ℝ) ^ 2 * q ^ i) + q ^ i := by
    intro i
    have hqi : 0 ≤ q ^ i := pow_nonneg hq0 i
    have : ((i : ℝ) + 1) ^ 2 ≤ 4 * (i : ℝ) ^ 2 + 1 := by
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst hi; norm_num
      · have : (1 : ℝ) ≤ i := by exact_mod_cast hi
        nlinarith
    nlinarith
  calc ∑ i ∈ range k, ((i : ℝ) + 1) ^ 2 * q ^ i
      ≤ ∑ i ∈ range k, (4 * ((i : ℝ) ^ 2 * q ^ i) + q ^ i) := sum_le_sum fun i _ => hle i
    _ = 4 * ∑ i ∈ range k, (i : ℝ) ^ 2 * q ^ i + ∑ i ∈ range k, q ^ i := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ _ := by
        gcongr
        · exact s2.sum_le_tsum _ fun i _ => mul_nonneg (sq_nonneg _) (pow_nonneg hq0 i)
        · exact s0.sum_le_tsum _ fun i _ => pow_nonneg hq0 i

end TetrominoDeposition.Cell.Edge

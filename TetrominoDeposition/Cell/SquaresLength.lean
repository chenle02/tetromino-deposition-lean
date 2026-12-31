/-
Le Chen. The block length and the number of blocks in the average of squares. Book, Chapter
16.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter

namespace TetrominoDeposition.Gaussian.SquaresProof

/-- The length is a bounded power of the number of blocks. -/
lemma length_power {β : ℝ} (hβ : 0 < β) {n l m K : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) (hln : l ≤ n)
    (hu : (l:ℝ) ≤ 2 * (n:ℝ) ^ (1-β)) (hm : 2 ≤ m)
    (h1 : (n:ℝ)/l ≤ (m:ℝ)^2) (hK : 3/β ≤ K) : l ≤ m ^ K := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have l0 : (0:ℝ) < l := by exact_mod_cast hl
  have m2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0:ℝ) < m := by linarith
  have h2 : (n:ℝ)^β ≤ (m:ℝ)^(3:ℝ) := by
    have e : (n:ℝ) = (n:ℝ)^(1-β) * (n:ℝ)^β := by
      rw [← Real.rpow_add n0]; simp
    have p := Real.rpow_pos_of_pos n0 (1-β)
    have h3 : (n:ℝ) ≤ (m:ℝ)^2 * l := (div_le_iff₀ l0).mp h1
    have h4 : (n:ℝ)^(1-β) * (n:ℝ)^β ≤ (n:ℝ)^(1-β) * (2*(m:ℝ)^2) := by
      rw [← e]; nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (m:ℝ))]
    have h5 := le_of_mul_le_mul_left h4 p
    have : (m:ℝ)^(3:ℝ) = (m:ℝ)*(m:ℝ)^2 := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [this]; nlinarith [sq_nonneg (m:ℝ)]
  have h6 : (n:ℝ) ≤ (m:ℝ)^(K:ℝ) := by
    have := Real.rpow_le_rpow (by positivity) h2 (show 0 ≤ 1/β by positivity)
    rw [← Real.rpow_mul n0.le, ← Real.rpow_mul m0.le, mul_one_div_cancel hβ.ne',
      Real.rpow_one] at this
    refine this.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
    rwa [mul_one_div]
  rw [Real.rpow_natCast] at h6
  exact hln.trans (by exact_mod_cast h6)

/-- For large n the blocks are many, not too long, and the bias is below the error. -/
lemma lengths {β δ : ℝ} (h0 : 0 < β) (h : β < min (δ/4) (1/4)) (m₀ : ℕ) :
    ∃ (A : ℝ) (n₀ : ℕ), 0 < A ∧ ∀ n : ℕ, n₀ ≤ n →
      let l := ⌊(n:ℝ) ^ (1-β) + 1/2⌋₊
      let m := ⌈((l:ℝ) / n) ^ (-(1:ℝ)/2)⌉₊
      1 ≤ l ∧ 1 ≤ m ∧ m₀ ≤ m ∧ l ≤ m ^ ⌈3/β⌉₊ ∧
        ((l:ℝ) ^ (-δ)) ^ 2 ≤ A * (m:ℝ) ^ (-(1:ℝ)/28) := by
  have hβδ := h.trans_le (min_le_left _ _)
  have hβ4 := h.trans_le (min_le_right _ _)
  have hδ : 0 < δ := by linarith
  have ht : Tendsto (fun n : ℕ => (n:ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop h0).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp
    ((ht.eventually_ge_atTop (2 * ((m₀:ℝ) + 2) ^ 2)).and (eventually_ge_atTop 1))
  refine ⟨(2:ℝ) ^ (2*δ) * 8, n₁, by positivity, ?_⟩
  intro n hn l m
  obtain ⟨hb, hn1⟩ := hn₁ n hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have n0 : (0:ℝ) < n := by linarith
  set a := (n:ℝ) ^ (1-β) with ha
  set b := (n:ℝ) ^ β with hbdef
  have a1 : 1 ≤ a := Real.one_le_rpow n1 (by linarith)
  have hab : a * b = n := by rw [ha, hbdef, ← Real.rpow_add n0]; simp
  have hm0 : (0:ℝ) ≤ m₀ := Nat.cast_nonneg _
  have b8 : 8 ≤ b := by nlinarith
  have hlu : (l:ℝ) ≤ a + 1/2 := Nat.floor_le (by linarith)
  have hll : a + 1/2 < (l:ℝ) + 1 := Nat.lt_floor_add_one _
  have hl1 : 1 ≤ l := Nat.le_floor (by push_cast; linarith)
  have l1 : (1:ℝ) ≤ l := by exact_mod_cast hl1
  have l0 : (0:ℝ) < l := by linarith
  have hla : a / 2 ≤ l := by linarith
  have hl2 : (l:ℝ) ≤ 2 * a := by linarith
  have hln : l ≤ n := by
    have : (l:ℝ) ≤ n := by rw [← hab]; nlinarith
    exact_mod_cast this
  set w := ((l:ℝ) / n) ^ (-(1:ℝ)/2) with hw
  have w0 : 0 < w := by positivity
  have hw2 : w ^ 2 = n / l := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one]
  have hlow : b / 2 ≤ n / l := by
    rw [le_div_iff₀ l0, ← hab]; nlinarith
  have hupp : (n:ℝ) / l ≤ 2 * b := by
    rw [div_le_iff₀ l0, ← hab]; nlinarith
  have hwm : w ≤ m := Nat.le_ceil _
  have hmw : (m:ℝ) < w + 1 := Nat.ceil_lt_add_one w0.le
  have hw3 : (m₀:ℝ) + 2 ≤ w := by
    refine (sq_le_sq₀ (by positivity) w0.le).mp ?_
    rw [hw2]; linarith
  have hmm : m₀ + 2 ≤ m := by
    have : (m₀:ℝ) + 2 ≤ m := hw3.trans hwm
    exact_mod_cast this
  have m0 : (0:ℝ) < m := by linarith
  refine ⟨hl1, by omega, by omega, ?_, ?_⟩
  · refine length_power h0 hn1 hl1 hln hl2 (by omega) ?_ (Nat.le_ceil _)
    rw [← hw2]
    exact pow_le_pow_left₀ w0.le hwm 2
  · have k1 : (m:ℝ) ^ ((1:ℝ)/28) ≤ 8 * (n:ℝ) ^ (β/56) := by
      have e : (m:ℝ) ^ ((1:ℝ)/28) = ((m:ℝ) ^ 2) ^ ((1:ℝ)/56) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul m0.le]; norm_num
      have h2 : (m:ℝ) ^ 2 ≤ 8 * b := by
        have : (m:ℝ) ^ 2 ≤ (2 * w) ^ 2 := pow_le_pow_left₀ m0.le (by linarith) 2
        rw [mul_pow, hw2] at this
        linarith
      rw [e]
      refine (Real.rpow_le_rpow (by positivity) h2 (by norm_num)).trans ?_
      rw [Real.mul_rpow (by norm_num) (by positivity), hbdef, ← Real.rpow_mul n0.le,
        show β * (1/56) = β/56 by ring]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    have k2 : ((l:ℝ) ^ (-δ)) ^ 2 ≤ (2:ℝ) ^ (2*δ) * (n:ℝ) ^ (-((1-β)*(2*δ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul l0.le,
        show -δ * ((2:ℕ):ℝ) = -(2*δ) by push_cast; ring]
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hla (by linarith)).trans_eq ?_
      rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        div_inv_eq_mul, ha, ← Real.rpow_mul n0.le, mul_comm]
      congr 2; ring
    have k3 : (n:ℝ) ^ (β/56) * (n:ℝ) ^ (-((1-β)*(2*δ))) ≤ 1 := by
      rw [← Real.rpow_add n0]
      exact Real.rpow_le_one_of_one_le_of_nonpos n1 (by nlinarith)
    rw [show -(1:ℝ)/28 = -(1/28) by ring, Real.rpow_neg m0.le, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    calc _ ≤ ((2:ℝ) ^ (2*δ) * (n:ℝ) ^ (-((1-β)*(2*δ)))) * (8 * (n:ℝ) ^ (β/56)) := by gcongr
      _ = (2:ℝ) ^ (2*δ) * 8 * ((n:ℝ) ^ (β/56) * (n:ℝ) ^ (-((1-β)*(2*δ)))) := by ring
      _ ≤ (2:ℝ) ^ (2*δ) * 8 * 1 := by gcongr
      _ = _ := mul_one _

end TetrominoDeposition.Gaussian.SquaresProof

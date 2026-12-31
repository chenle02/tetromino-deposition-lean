/-
Le Chen. Paying for polynomially many replacements and windows. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedRecoveryAccounting

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply

universe u

namespace FixedCount

lemma fee_poly {A : ℝ} (ha : 1 ≤ A) (j : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x : ℝ, 1 ≤ x → fee A x j ≤ K * x^K := by
  let U := A * 2^A + 2
  let K := max (2*U^(j+2)*A) (A*((j+2:ℕ):ℝ))
  have hk : A*((j+2:ℕ):ℝ) ≤ K := le_max_right _ _
  have hu : 0 < U := by unfold U; positivity
  have h1 : 1 ≤ K := le_trans (one_le_mul_of_one_le_of_one_le ha (by norm_cast; omega)) hk
  refine ⟨K, h1, fun x hx => ?_⟩
  let d := (budget A x : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hx1 : 1 ≤ x^A := Real.one_le_rpow hx (by positivity)
  have hd1 : 1+d ≤ U*x^A := by
    have hc : d < A * (1+x)^A + 1 := Nat.ceil_lt_add_one (by positivity)
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ 1+x) (by linarith : 1+x ≤ 2*x)
      (by positivity : 0 ≤ A)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hp
    unfold U
    linarith [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ A)]
  calc
    fee A x j ≤ (1+d) * ((2*(1+d)) * (1+d)^j) * A := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (by change d ≤ _; linarith)
        (mul_le_mul_of_nonneg_right (by change 2*d+1 ≤ _; linarith) (by positivity))
        (by positivity) (by positivity)) (by positivity)
    _ = 2 * (1+d)^(j+2) * A := by ring
    _ ≤ 2 * (U*x^A)^(j+2) * A := by gcongr
    _ = 2 * U^(j+2) * A * x^(A*((j+2:ℕ):ℝ)) := by
      rw [mul_pow, Real.rpow_mul_natCast (by positivity)]
      ring
    _ ≤ K * x^K := mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hx hk) (by positivity) (by positivity)

/-- Use a larger lower threshold so the polynomial costs can be
absorbed in half of the original decay, at the same exponent β. -/
lemma decay {K c β : ℝ} (hc : 0 < c) (hb : 0 < β) :
    ∃ R : ℝ, ∀ x : ℝ, 1 ≤ x → R ≤ x →
      x^K * Real.exp (-c * x^β) ≤ Real.exp (-(c/2) * x^β) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (K/β) (c/2)
    (by positivity)).comp (tendsto_rpow_atTop hb)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨R, fun x hx hr => ?_⟩
  have h : (x^β)^(K/β) * Real.exp (-(c/2) * x^β) < 1 := hR x hr
  rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hb.ne'] at h
  have g := mul_le_mul_of_nonneg_right h.le (Real.exp_pos (-(c/2) * x^β)).le
  rwa [mul_assoc, ← Real.exp_add, show -(c/2) * x^β + -(c/2) * x^β = -c * x^β by ring,
    one_mul] at g

/-- One coefficient covers the short search and all successful changes. -/
lemma coefficient {A K L P : ℝ} (ha : 1 ≤ A)
    (j : ℕ) (δ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ K ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      max (2 * (L * x^P)^(j+1)) (K * x^K * Real.exp (A * x^δ)) ≤
        C * (1+x)^C * Real.exp (C * x^δ) := by
  let C := max (max A K) (max (2*L^(j+1)) (P*((j+1:ℕ):ℝ)))
  have ha' : A ≤ C := le_trans (le_max_left _ K) (le_max_left _ _)
  have hk' : K ≤ C := le_trans (le_max_right A _) (le_max_left _ _)
  have hl' : 2*L^(j+1) ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hp' : P*((j+1:ℕ):ℝ) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1 := ha.trans ha'
  refine ⟨C, h1, hk', fun x hx => ?_⟩
  have hxc := Real.rpow_le_rpow (by positivity : 0 ≤ x) (by linarith : x ≤ 1+x)
    (by positivity : 0 ≤ C)
  refine max_le ?_ ?_
  · rw [mul_pow, ← mul_assoc, ← Real.rpow_mul_natCast (by positivity)]
    exact (mul_le_mul hl' ((Real.rpow_le_rpow_of_exponent_le hx hp').trans hxc)
      (by positivity) (by positivity)).trans (le_mul_of_one_le_right
        (by positivity) (Real.one_le_exp_iff.mpr (by positivity)))
  · exact mul_le_mul (mul_le_mul hk' ((Real.rpow_le_rpow_of_exponent_le hx hk').trans hxc)
      (by positivity) (by positivity)) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right ha' (by positivity))) (by positivity) (by positivity)

end FixedCount

end TetrominoDeposition.Cell

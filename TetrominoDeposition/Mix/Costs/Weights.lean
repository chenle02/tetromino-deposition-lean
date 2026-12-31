/-
Le Chen. Proof of L:mix-cost: the weights of the bins. The bin of index c
has the parameter w + 2 log(2 + |c|), whose failures have a finite sum. The gain of a distant
bin is paid by the displacement. Book, Chapter 19.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix.Costs

/-- The parameter of the bin of index c. -/
def level (w : ℝ) (c : ℤ) : ℝ := w + 2 * Real.log (2 + |(c:ℝ)|)

lemma level_ge {w : ℝ} (c : ℤ) : w ≤ level w c := by
  have : 0 ≤ Real.log (2 + |(c:ℝ)|) := Real.log_nonneg (by linarith [abs_nonneg (c:ℝ)])
  unfold level
  linarith

lemma level_exp (w : ℝ) (c : ℤ) :
    Real.exp (-level w c) = Real.exp (-w) * (1 / (2 + |(c:ℝ)|) ^ 2) := by
  have h : 0 < 2 + |(c:ℝ)| := by positivity
  rw [level, neg_add, Real.exp_add, ← Real.log_rpow h 2 |>.trans rfl, Real.exp_neg (Real.log _),
    Real.exp_log (by positivity), one_div]
  norm_num

/-- The failures of all bins have a finite sum. -/
theorem level_sum : ∃ Z : ℝ, 1 ≤ Z ∧ ∀ (w : ℝ) (F : Finset ℤ),
    ∑ c ∈ F, Real.exp (-level w c) ≤ Z * Real.exp (-w) := by
  have h1 : Summable fun c : ℤ => 1 / (2 + |(c:ℝ)|) ^ 2 := by
    have h2 : Summable fun c : ℤ => 1 / (c:ℝ) ^ 2 := Real.summable_one_div_int_pow.2 one_lt_two
    refine Summable.of_norm_bounded_eventually h2 ?_
    refine (Set.finite_singleton (0:ℤ)).subset fun c hc => ?_
    by_contra h0
    refine hc ?_
    have h3 : 0 < |(c:ℝ)| := abs_pos.2 (by exact_mod_cast h0)
    change ‖1 / (2 + |(c:ℝ)|) ^ 2‖ ≤ 1 / (c:ℝ) ^ 2
    rw [Real.norm_of_nonneg (by positivity), ← sq_abs (c:ℝ)]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr; linarith)
  refine ⟨max 1 (∑' c : ℤ, 1 / (2 + |(c:ℝ)|) ^ 2), le_max_left _ _, fun w F => ?_⟩
  simp only [level_exp]
  rw [← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact (h1.sum_le_tsum F fun c _ => by positivity).trans (le_max_right _ _)

/-- A power of the parameter of a distant bin is paid by its distance. -/
theorem level_paid (k : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w θ : ℝ, 1 ≤ w → 0 ≤ θ →
      L * (w + 2 * Real.log (6 + θ)) ^ k ≤ θ + C * w ^ (2 * k) := by
  -- log(6 + θ) is a small power of 6 + θ
  have hk : (0:ℝ) < 2 * k + 1 := by positivity
  let a := 1 + 2 * (2 * (k:ℝ) + 1)
  have ha : 1 ≤ a := by simp only [a]; linarith
  let b := L * a ^ k
  have hb : 0 ≤ b := by positivity
  refine ⟨b ^ 2 + b + 6, by nlinarith, fun w θ hw hθ => ?_⟩
  let y := (6 + θ) ^ (1 / (2 * (k:ℝ) + 1))
  have hy1 : 1 ≤ y := Real.one_le_rpow (by linarith) (by positivity)
  have h1 : Real.log (6 + θ) ≤ (2 * k + 1) * y := by
    have := Real.log_le_rpow_div (x := 6 + θ) (ε := 1 / (2 * (k:ℝ) + 1)) (by linarith)
      (by positivity)
    rwa [div_eq_mul_inv, one_div, inv_inv, mul_comm, ← one_div] at this
  have h2 : y ^ (2 * k + 1) = 6 + θ := by
    simp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    push_cast
    rw [one_div_mul_cancel hk.ne', Real.rpow_one]
  have h3 : (y ^ k) ^ 2 ≤ 6 + θ := by
    rw [← h2, ← pow_mul, mul_comm k 2]
    exact pow_le_pow_right₀ hy1 (Nat.le_succ _)
  have h4 : 0 ≤ Real.log (6 + θ) := Real.log_nonneg (by linarith)
  have h5 : w + 2 * Real.log (6 + θ) ≤ a * (w * y) := by
    have e1 : w ≤ w * y := le_mul_of_one_le_right (by linarith) hy1
    have e2 : y ≤ w * y := le_mul_of_one_le_left (by linarith) hw
    simp only [a]
    nlinarith
  have h6 : L * (w + 2 * Real.log (6 + θ)) ^ k ≤ b * w ^ k * y ^ k := by
    calc _ ≤ L * (a * (w * y)) ^ k := by gcongr
      _ = _ := by simp only [b]; rw [mul_pow, mul_pow]; ring
  have h7 : b * w ^ k * y ^ k ≤ (y ^ k) ^ 2 + (b * w ^ k) ^ 2 := by
    nlinarith [sq_nonneg (y ^ k - b * w ^ k), sq_nonneg (y ^ k), sq_nonneg (b * w ^ k)]
  have h8 : 1 ≤ w ^ (2 * k) := one_le_pow₀ hw
  have h9 : (b * w ^ k) ^ 2 = b ^ 2 * w ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]
  nlinarith

end TetrominoDeposition.Mix.Costs

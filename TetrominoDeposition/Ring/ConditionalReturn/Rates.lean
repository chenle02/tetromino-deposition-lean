/-
Le Chen. Choosing a dyadic level for a prescribed moment. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.Target
public import TetrominoDeposition.Ring.ConditionalLocal.Growth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Returns

open Graphical Lift Confined Box

/-- One logarithmic parameter pays for all time cells and all spatial bins.
Choose the first level independently of the duration and width. -/
lemma rates {K p R a c r : ℝ} (hK : 1 ≤ K) (hp : 1 ≤ p) (hR : 1 ≤ R)
    (ha : 0 < a) (hc : 0 < c) (t₀ : ℝ) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∃ u : ℝ, 1 ≤ u ∧ t₀ ≤ 2^j ∧
      K*u^p ≤ 2^j ∧ 32*K*R*u^p ≤ ((2:ℝ)^j)^a ∧
      4^j * Real.exp (-u) ≤ Real.exp (-(r*j)) ∧
      Real.exp (-(c*4^j)) ≤ Real.exp (-(r*j)) := by
  let D := max 1 ((r + Real.log 4) / (2 * Real.log 2))
  have hD : 1 ≤ D := le_max_left _ _
  have hD' := Real.one_le_rpow hD (zero_le_one.trans hp)
  have hlog : r + Real.log 4 ≤ D * (2 * Real.log 2) :=
    (div_le_iff₀ (mul_pos zero_lt_two (Real.log_pos one_lt_two))).mp (le_max_right _ _)
  have hC : 1 ≤ 32 * K * D^p :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hK) hD'
  obtain ⟨m,hm⟩ := parameter_growth hC hR hp (le_refl 1) (lt_min ha zero_lt_one)
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop m,ht.eventually (eventually_ge_atTop t₀),
    ht.eventually (eventually_ge_atTop (1/c))] with j hj hjt hjc
  let u := D * parameter 1 j
  have hu : 1 ≤ u := one_le_mul_of_one_le_of_one_le hD (parameter_one le_rfl j)
  have hX : 1 ≤ (2:ℝ)^j := one_le_pow₀ one_le_two
  have hg : 32*K*R*u^p ≤ ((2:ℝ)^j)^(min a 1) := by
    unfold u
    rw [Real.mul_rpow (zero_le_one.trans hD) (zero_le_one.trans (parameter_one le_rfl j))]
    exact le_trans (le_of_eq (by ring)) (hm j hj)
  have hb : K*u^p ≤ (2:ℝ)^j := by
    have hs := Real.rpow_le_rpow_of_exponent_le hX (min_le_right a 1)
    rw [Real.rpow_one] at hs
    apply le_trans _ (hg.trans hs)
    exact mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left (zero_le_one.trans hK) (by norm_num : (1:ℝ) ≤ 32)).trans
        (le_mul_of_one_le_right (by positivity) hR)) (by positivity)
  have hrate : (r + Real.log 4) * j ≤ u := by
    refine (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg j)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hD)
    rw [parameter,Real.log_pow]
    linarith
  refine ⟨u,hu,hjt,hb,hg.trans (Real.rpow_le_rpow_of_exponent_le hX (min_le_left _ _)),?_,?_⟩
  · rw [← Real.exp_log (by positivity : (0:ℝ) < 4^j),Real.log_pow,← Real.exp_add,
      Real.exp_le_exp]
    linarith only [hrate]
  · have hl : r*j ≤ u := (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)))
      (Nat.cast_nonneg j)).trans hrate
    rw [Real.exp_le_exp,neg_le_neg_iff]
    refine hl.trans ((Real.self_le_rpow_of_one_le hu hp).trans
      ((le_mul_of_one_le_left (by positivity) hK).trans (hb.trans ?_)))
    rw [show (4:ℝ)^j = 2^j * 2^j by rw [← mul_pow]; norm_num,← mul_assoc]
    exact le_mul_of_one_le_left (by positivity)
      (by rw [mul_comm]; exact (div_le_iff₀ hc).mp hjc)

end TetrominoDeposition.Ring.Returns

/-
Le Chen. Parameters and choice of the finest mesh for returns at one site. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalBox.Level
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter

namespace TetrominoDeposition.Ring.Returns

def parameter (U : ℝ) (j : ℕ) := U + 2 * Real.log ((2 : ℝ)^j)

lemma parameter_one {U : ℝ} (hU : 1 ≤ U) (j : ℕ) : 1 ≤ parameter U j :=
  hU.trans (le_add_of_nonneg_right (mul_nonneg zero_le_two
    (Real.log_nonneg (one_le_pow₀ one_le_two))))

/-- Start testing only when the logarithmic parameter to the join power
fits within the chosen fraction of the ratio exponent. -/
lemma parameter_growth {C R q U d : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) (hq : 1 ≤ q)
    (hU : 1 ≤ U) (hd : 0 < d) :
    ∃ m : ℕ, ∀ j : ℕ, m ≤ j → C * R * (parameter U j)^q ≤ ((2 : ℝ)^j)^d := by
  let A := C * R * (3 : ℝ)^q
  have hA : 0 < A := by unfold A; positivity
  have hg : ∀ᶠ x : ℝ in atTop, C * R * (U + 2 * Real.log x)^q ≤ x^d := by
    filter_upwards [eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop U),
      (isLittleO_log_rpow_rpow_atTop q hd).bound (inv_pos.mpr hA)] with x hx hl h
    have hx' := zero_le_one.trans hx
    have hl' := Real.log_nonneg hx
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl' q),
      abs_of_nonneg (Real.rpow_nonneg hx' d)] at h
    rw [le_inv_mul_iff₀ hA] at h
    calc
      _ ≤ C * R * (3 * Real.log x)^q :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (by linarith only [hl]) (zero_le_one.trans hq)) (by positivity)
      _ = A * (Real.log x)^q := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hl']
        exact (mul_assoc _ _ _).symm
      _ ≤ _ := h
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  exact eventually_atTop.mp (ht.eventually hg)

/-- Stop at a mesh between T^d and twice T^d. The lower bound on T
ensures this level is no earlier than the first tested level m. -/
lemma power_mesh {t₀ d : ℝ} (ht : 1 ≤ t₀) (hd : 0 < d) (hd' : d < 1) (m : ℕ) :
    ∃ S : ℝ, t₀ ≤ S ∧ ∀ T : ℝ, S ≤ T → t₀ ≤ T^d ∧
      ∃ k : ℕ, m ≤ k ∧ (∀ j ≤ k, T^d ≤ T / 2^j) ∧ T / 2^k ≤ 2*T^d := by
  have hg : ∀ᶠ T : ℝ in atTop, t₀ ≤ T^d ∧ (2 : ℝ)^(m+1) ≤ T^(1-d) :=
    ((tendsto_rpow_atTop hd).eventually (eventually_ge_atTop t₀)).and
      ((tendsto_rpow_atTop (sub_pos.mpr hd')).eventually (eventually_ge_atTop _))
  obtain ⟨S,hS⟩ := eventually_atTop.mp hg
  refine ⟨max t₀ S, le_max_left _ _, ?_⟩
  intro T hT
  obtain ⟨h₀,hS'⟩ := max_le_iff.mp hT
  obtain ⟨hl,hm⟩ := hS T hS'
  have hpos := zero_lt_one.trans_le (ht.trans h₀)
  have hpow := zero_lt_one.trans_le (ht.trans hl)
  rw [Real.rpow_sub hpos, Real.rpow_one] at hm
  have hle : T^d ≤ T :=
    (one_le_div hpow).mp ((one_le_pow₀ one_le_two).trans hm)
  obtain ⟨k,hk,hend⟩ := Box.last_level hpow hle
  refine ⟨hl,k,?_,hk,hend⟩
  have hmk : (2 : ℝ)^(m+1) ≤ 2^(k+1) := by
    refine hm.trans ((div_le_iff₀ hpow).mpr ?_)
    exact ((div_le_iff₀ (by positivity)).mp hend).trans_eq (by rw [pow_succ]; ring)
  exact Nat.le_of_succ_le_succ ((pow_le_pow_iff_right₀ one_lt_two).mp hmk)

end TetrominoDeposition.Ring.Returns

/-
Le Chen. Absorbing the logarithmic allowance and summing over distant visits. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.ConditionalExit.Target
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Ring.Escape

/-- A fixed choice of the exponential rate leaves room for both logarithmic
allowances once the first shell is sufficiently far away. -/
lemma parameters {K : ℝ} (hK : 1 ≤ K) :
    ∃ c d₀ : ℝ, 0 < c ∧ 1 ≤ d₀ ∧ ∀ j : ℝ, d₀ ≤ j →
      1 ≤ c*j ∧ 2*K*(c*j + Real.log (2 + (2*j+1))) ≤ j/4 := by
  have h16 : 0 < 16*K := by positivity
  have h80 : 0 < 80*K := by positivity
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.bound (inv_pos.mpr h80))
  refine ⟨(16*K)⁻¹, max (16*K) L, inv_pos.mpr h16, ?_, ?_⟩
  · exact le_max_of_le_left (by linarith)
  intro j hj
  obtain ⟨hjK,hjL⟩ := max_le_iff.mp hj
  refine ⟨(one_le_inv_mul₀ h16).mpr hjK, ?_⟩
  have hj' : 1 ≤ j := by linarith
  have hx : 1 ≤ 2 + (2*j+1) := by linarith
  have hlog := hL (2 + (2*j+1)) (by linarith)
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx),
    abs_of_nonneg (Real.log_nonneg hx)] at hlog
  rw [le_inv_mul_iff₀ h80] at hlog
  have he : (16*K)*((16*K)⁻¹*j) = j := by
    rw [← mul_assoc, mul_inv_cancel₀ h16.ne', one_mul]
  linarith only [he,hlog,hj']

private lemma shell_decay {c d : ℝ} (hd : 1 ≤ c*d) (n : ℕ) :
    Real.exp (-(c*(d*2^n))) ≤ Real.exp (-(c*d)) * (1/2 : ℝ)^n := by
  have hp : (n : ℝ) + 1 ≤ 2^n := by
    exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  have h₂ : (1/2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hn := Nat.cast_nonneg (α := ℝ) n
  rw [h₂, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hp (zero_le_one.trans hd),
    mul_le_mul_of_nonneg_right hd hn,
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)) hn]

lemma union_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K c d : ℝ} (hK : 1 ≤ K) (hd : 1 ≤ c*d) (F : ℕ → Set Ω)
    (hf : ∀ n, P.real (F n) ≤ K * Real.exp (-(c*(d*2^n)))) :
    P.real (⋃ n, F n) ≤ (2*K)*Real.exp (-(c*d)) := by
  let g := fun n : ℕ => K * Real.exp (-(c*d)) * (1/2 : ℝ)^n
  have hg (n : ℕ) : 0 ≤ g n := by unfold g; positivity
  have hs : HasSum g (K * Real.exp (-(c*d)) * 2) :=
    hasSum_geometric_two.mul_left _
  have he : (2*K)*Real.exp (-(c*d)) = K * Real.exp (-(c*d)) * 2 := by ring
  rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ (2*K)*Real.exp (-(c*d)) by positivity),
    ofReal_measureReal, he, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hg hs.summable]
  refine (measure_iUnion_le F).trans (tsum_le_tsum fun n => ?_)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((hf n).trans ?_)
  unfold g
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (shell_decay hd n) (zero_le_one.trans hK)

end TetrominoDeposition.Ring.Escape

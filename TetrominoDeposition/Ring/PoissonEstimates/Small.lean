/-
Le Chen. Early width by subtraction while the line scale is small. Book P:rc-poisson, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.PoissonEstimates.Target
import TetrominoDeposition.Ring.Apart.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Filter

namespace TetrominoDeposition.Ring.PoissonEstimates

lemma small_time {B : ℝ → ℝ} {t₀ a R k K : ℝ} (hr : Box.firstRatios B t₀ a R)
    (hk : 0 < k) (hK : 0 < K) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ T t : ℝ, t₀ ≤ t → t ≤ T → t ≤ ε*T →
      K * (B t)^2 ≤ (k/2) * (B T)^2 := by
  let H := Real.sqrt (K / (k/2))
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hr.2.1).eventually (eventually_ge_atTop (H*R)))
  have hn : 1 ≤ max 1 m := le_max_left _ _
  have hn' := zero_lt_one.trans_le hn
  refine ⟨1 / max 1 m, one_div_pos.mpr hn', div_le_self zero_le_one hn, ?_⟩
  intro T t ht htT hsmall
  have ht' := zero_lt_one.trans_le (hr.1.trans ht)
  have hm' : m ≤ T/t := by
    refine (le_max_right 1 m).trans ((le_div_iff₀ ht').mpr ?_)
    rw [div_mul_eq_mul_div, one_mul] at hsmall
    exact (mul_comm _ _).le.trans ((le_div_iff₀ hn').mp hsmall)
  have hR := zero_lt_one.trans_le hr.2.2.1
  have h : H ≤ B T / B t :=
    ((le_div_iff₀ hR).mpr (hm _ hm')).trans (hr.2.2.2.2.2 t T ht htT).1
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (div_nonneg hK.le (half_pos hk).le), div_pow] at hs
  rw [mul_comm (k/2)]
  exact (div_le_div_iff₀ (half_pos hk) (pow_pos (hr.2.2.2.1 t ht) 2)).mp hs

lemma subtract_width {D V U W l k K : ℝ} (hl : 0 < l) (hW : 0 ≤ W)
    (hv : Crossover.bounds k K V W) (hu : Crossover.bounds k K U (W^2/l))
    (he : V = D + U) (hs : K*W ≤ (k/2)*l) : k/2 * W ≤ D := by
  have h : U ≤ k/2 * W := by
    refine hu.2.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hl, sq, ← mul_assoc, mul_right_comm (k/2)]
    exact mul_le_mul_of_nonneg_right hs hW
  linarith only [hv.1, he, h]

end TetrominoDeposition.Ring.PoissonEstimates

/-
Le Chen. Choice of the last level and the square-root bound for the spatial scale. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalBox.Target
public import TetrominoDeposition.Ring.DyadicBox.Grid

import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Box

open Graphical Lift Confined

lemma last_level {t₀ T : ℝ} (ht : 0 < t₀) (hT : t₀ ≤ T) :
    ∃ k : ℕ, (∀ j ≤ k, t₀ ≤ T / 2^j) ∧ T / 2^k ≤ 2*t₀ := by
  obtain ⟨k,hl,hu⟩ := exists_nat_pow_near ((one_le_div ht).mpr hT) (show (1:ℝ) < 2 by norm_num)
  refine ⟨k,fun j hj => ?_,?_⟩
  · apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact (le_div_iff₀ ht).mp ((pow_le_pow_right₀ one_le_two hj).trans hl)
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [pow_succ] at hu
    exact ((div_lt_iff₀ ht).mp hu).le.trans_eq (by ring)

lemma mesh_real {s t : Time} (hst : s ≤ t) (j : ℕ) :
    (((t-s) / 2^j : Time) : ℝ) = ((t:ℝ)-s) / 2^j := by
  rw [NNReal.coe_div,NNReal.coe_pow,NNReal.coe_ofNat,NNReal.coe_sub hst]

lemma cell_duration {s t : Time} (hst : s ≤ t) (j i : ℕ) :
    (grid s t j (i+1) : ℝ) - grid s t j i = ((t:ℝ)-s) / 2^j := by
  rw [← mesh_real hst]
  simp only [grid,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc,
    NNReal.coe_add,add_sub_cancel_left]

lemma width_comparison {B : ℝ → ℝ} {t₀ a R T : ℝ} (hr : firstRatios B t₀ a R)
    (hT : t₀ ≤ T) {j : ℕ} (hl : t₀ ≤ T / 2^j) :
    B (T / 2^j) ≤ B T ∧ (B T)^2 ≤ 2^j * (B (T / 2^j))^2 := by
  have ht := zero_lt_one.trans_le (hr.1.trans hT)
  have hs := div_le_self ht.le (one_le_pow₀ (n:=j) one_le_two)
  have hb := hr.2.2.2.1 _ hl
  refine ⟨hr.2.2.2.2.1 hl hT hs,?_⟩
  have h := (hr.2.2.2.2.2 _ _ hl hs).2
  rw [div_div_cancel₀ ht.ne'] at h
  have hsqr := pow_le_pow_left₀ (hr.2.2.2.1 _ hT).le ((div_le_iff₀ hb).mp h) 2
  rwa [mul_pow,Real.sq_sqrt (by positivity)] at hsqr

end TetrominoDeposition.Ring.Box

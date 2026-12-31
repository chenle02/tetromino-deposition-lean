/-
Le Chen. One choice of constants for duration, probability, radius and loss. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalJoin.Target

import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Connections

open Graphical

/-- The factor 16 leaves a strict margin between the inclusive connection
threshold and the sharp inequality in the distant-visit test. -/
lemma choose_constants {t₀ d₀ D C M r p : ℝ} (ht : 1 ≤ t₀) (hd : 1 ≤ d₀)
    (hD : 1 ≤ D) (hC : 0 < C) (hM : 1 ≤ M) (hr : 0 < r) :
    ∃ K q : ℝ, D ≤ K ∧ 1 ≤ q ∧ C + 2*M ≤ K ∧
      ∀ u : ℝ, 1 ≤ u →
        t₀ ≤ K*u^q ∧ d₀ ≤ K*u^q ∧ 4*D ≤ K*u^q ∧
        16*(C*u^p) ≤ K*u^q ∧ u ≤ r*(K*u^q) := by
  let K := t₀ + d₀ + 4*D + 16*C + 2*M + r⁻¹
  let q := max 1 p
  have hi := inv_pos.mpr hr
  have hq : 1 ≤ q := le_max_left _ _
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,q,by unfold K; linarith,hq,by unfold K; linarith,?_⟩
  intro u hu
  have huq : u ≤ u^q := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu hq
  have hku := le_mul_of_one_le_right hK.le (hu.trans huq)
  have hcost : 16*C ≤ K := by unfold K; linarith
  have hscale : 1 ≤ r * K := by
    rw [mul_comm,← div_le_iff₀ hr,one_div]
    unfold K
    linarith
  refine ⟨le_trans (by unfold K; linarith) hku, le_trans (by unfold K; linarith) hku,
    le_trans (by unfold K; linarith) hku,?_,?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul hcost (Real.rpow_le_rpow_of_exponent_le hu (le_max_right _ _))
      (by positivity) hK.le
  · rw [← mul_assoc]
    exact huq.trans (le_mul_of_one_le_left (by positivity) hscale)

end TetrominoDeposition.Ring.Connections

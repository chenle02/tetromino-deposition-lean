/-
Uniform two-sided score tail around the common mean `X.mean p u` at every site `y` and
every slope `|u| ≤ U`, with constants free of the fraction `α`. Adapts `both_sides` and
`sticky_tail` from `Mix/ScoreUniform.lean` (which fixed site `0`) using `sticky_moment`,
which already holds at every site `y`.
-/
module

public import TetrominoDeposition.Mix.ScoreUniform

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell Ages

lemma both_sides_at {S : Type*} [MeasurableSpace S] (X : Diagram S) {U u p β : ℝ}
    (hU : 0 ≤ U) (hu : |u| ≤ U) (hp : 0 ≤ p) (hb : 0 ≤ β)
    (hi : β ≤ 1 / (2 * (1 + stickyGain U))) (y : ℤ) :
    let Y := fun ω => X.score 0 p u y ω - X.mean p u
    let M := fun ω => Real.exp (β * Y ω) + Real.exp (-(β * Y ω))
    Integrable M X.law ∧
      (∫ ω, M ω ∂X.law) ≤ 2 * Real.exp ((1 + stickyGain U) ^ 2 * β ^ 2 * p) ∧
      ∀ ω, Real.exp (β * |Y ω|) ≤ M ω := by
  intro Y M
  have hD := gain_pos hU
  have hi' : β ≤ 1 / (2 * stickyGain U) := hi.trans (by gcongr; linarith)
  obtain ⟨h₁,e₁⟩ := sticky_moment X hU hu hp (θ := β) (by rwa [abs_of_nonneg hb]) y
  obtain ⟨h₂,e₂⟩ := sticky_moment X hU hu hp (θ := -β) (by rwa [abs_neg, abs_of_nonneg hb]) y
  simp only [neg_mul, neg_sq] at h₂ e₂
  have hle : Real.exp ((1 + stickyGain U ^ 2) * β ^ 2 * p) ≤
      Real.exp ((1 + stickyGain U) ^ 2 * β ^ 2 * p) := by
    refine Real.exp_le_exp.mpr ?_
    gcongr
    nlinarith
  refine ⟨h₁.add h₂,?_,fun ω => ?_⟩
  · unfold M Y
    rw [integral_add h₁ h₂, two_mul]
    exact add_le_add (e₁.trans hle) (e₂.trans hle)
  · unfold M
    rcases le_total 0 (X.score 0 p u y ω - X.mean p u) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h, mul_neg]
      exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma score_tail_at {S : Type*} [MeasurableSpace S] (X : Diagram S) {U u p z : ℝ}
    (hU : 0 ≤ U) (hu : |u| ≤ U) (hp : 0 < p) (hz : 0 ≤ z) (y : ℤ) :
    X.law.real {ω | z < |X.score 0 p u y ω - X.mean p u|} ≤
      2 * Real.exp (-(1 / (4 * (1 + stickyGain U) ^ 2)) * min (z ^ 2 / p) z) := by
  obtain ⟨β,hb,hi,he⟩ := ScoreSupply.parameter
    (show 1 ≤ 1 + stickyGain U by linarith [gain_pos hU]) hp hz
  obtain ⟨hm,hint,hmj⟩ := both_sides_at X hU hu hp.le hb hi y
  have ht := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => (Real.exp_pos _).le.trans (hmj ω)) hm (Real.exp (β * z))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (β * z))
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos (β * z)).le).trans
    (ht.trans (hint.trans ?_))
  · intro ω hw
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (le_of_lt (show z < |X.score 0 p u y ω - X.mean p u| from hw)) hb)).trans (hmj ω)
  · rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

lemma score_tail_at_le {S : Type*} [MeasurableSpace S] (X : Diagram S) {U u p z : ℝ}
    (hU : 0 ≤ U) (hu : |u| ≤ U) (hp : 0 < p) (hz : 0 ≤ z) (y : ℤ) :
    X.law.real {ω | z ≤ |X.score 0 p u y ω - X.mean p u|} ≤
      2 * Real.exp (-(1 / (4 * (1 + stickyGain U) ^ 2)) * min (z ^ 2 / p) z) := by
  obtain ⟨β,hb,hi,he⟩ := ScoreSupply.parameter
    (show 1 ≤ 1 + stickyGain U by linarith [gain_pos hU]) hp hz
  obtain ⟨hm,hint,hmj⟩ := both_sides_at X hU hu hp.le hb hi y
  have ht := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => (Real.exp_pos _).le.trans (hmj ω)) hm (Real.exp (β * z))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (β * z))
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos (β * z)).le).trans
    (ht.trans (hint.trans ?_))
  · intro ω hw
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hb)).trans (hmj ω)
  · rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

end TetrominoDeposition.Mix

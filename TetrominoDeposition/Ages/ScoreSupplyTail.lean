/-
Le Chen. Two signs of the exponential bound and the strict tail. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreSupplyParameter

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages.ScoreSupply

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {p s t a u D z : ℝ}

lemma both_signs (X : Diagram Ω) (hu : |u / X.d| ≤ D) (hp : 0 ≤ p)
    {β : ℝ} (hb : 0 ≤ β) (hi : β ≤ 1/(2*gainBound X.α D)) :
    let Y := fun ω => X.score 0 p u 0 ω - X.mean p u
    let M := fun ω => Real.exp (β * Y ω) + Real.exp (-β * Y ω)
    Integrable M X.law ∧
    (∫ ω, M ω ∂X.law) ≤ 2 * Real.exp (gainBound X.α D ^ 2 * β^2 * p) ∧
    ∀ ω, Real.exp (β * |Y ω|) ≤ M ω := by
  intro Y M
  obtain ⟨h₁,e₁⟩ := moment_gen X hu hp β (by rwa [abs_of_nonneg hb])
  obtain ⟨h₂,e₂⟩ := moment_gen X hu hp (-β) (by rwa [abs_neg, abs_of_nonneg hb])
  refine ⟨h₁.add h₂, ?_, ?_⟩
  · unfold M Y
    rw [integral_add h₁ h₂, two_mul]
    rw [neg_sq] at e₂
    exact add_le_add e₁ e₂
  · intro ω
    unfold M
    rcases le_total 0 (Y ω) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma strict_tail (X : Diagram Ω) (hu : |u / X.d| ≤ D) (hp : 0 < p) (hz : 0 ≤ z) :
    X.law.real {ω | z < |X.score 0 p u 0 ω - X.mean p u|} ≤
      2 * Real.exp (-(1/(4*gainBound X.α D ^ 2)) * min (z^2/p) z) := by
  obtain ⟨β,hb,hi,he⟩ := parameter (gainBound_ge X.α ((abs_nonneg _).trans hu)) hp hz
  obtain ⟨hm,hint,hmj⟩ := both_signs X hu hp.le hb hi
  have ht := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => (Real.exp_pos _).le.trans (hmj ω)) hm (Real.exp (β*z))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (β*z))
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos (β*z)).le).trans
    (ht.trans (hint.trans ?_))
  · intro ω hw
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (le_of_lt (show z < |X.score 0 p u 0 ω - X.mean p u| from hw)) hb)).trans (hmj ω)
  · rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

end TetrominoDeposition.Ages.ScoreSupply

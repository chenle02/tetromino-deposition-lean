/-
Le Chen. Rescaling the two suffix estimates to a smaller allowance. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PathTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u r l D ξ c C J : ℝ}

/-- The loss in the exponent pays for a constant enlargement of the
allowance. Below the original threshold the bound is at least one. -/
lemma Tails.allowance (ht : X.Tails c C u r l (J*D) ξ)
    (hc : 0 < c) (hC : 0 < C) (hJ : 1 ≤ J) (hD : 0 < D) (hl : 0 < l) :
    X.Tails (c/J) (C+Real.exp c) u r l D ξ := by
  intro e he z _
  have hj := zero_lt_one.trans_le hJ
  rcases le_total 1 (z/J) with h | h
  · obtain ⟨ha,hb⟩ := ht e he _ h
    have hp : C * Real.exp (-c*(z/J)) ≤ (C+Real.exp c) * Real.exp (-(c/J)*z) := by
      rw [show -c*(z/J) = -(c/J)*z by ring]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le)
        (Real.exp_pos _).le
    have heq : z/J * (J*D) = z*D := by rw [← mul_assoc,div_mul_cancel₀ _ hj.ne']
    constructor
    · intro i j hij hw
      have hw' := hw.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left hD.le hJ) hl.le)
      have h' := ha i j hij hw'
      unfold excess at h' ⊢
      rw [heq] at h'
      exact h'.trans hp
    intro p h₁
    have h' := hb p h₁
    rw [heq] at h'
    exact h'.trans hp
  have h₁ : 1 ≤ (C+Real.exp c) * Real.exp (-(c/J)*z) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.one_le_exp_iff,show -(c/J)*z = -(c*(z/J)) by ring]
    rw [← sub_eq_add_neg]
    exact sub_nonneg.mpr (mul_le_of_le_one_right hc.le h)
  exact ⟨fun _ _ _ _ => measureReal_le_one.trans h₁,fun _ _ => measureReal_le_one.trans h₁⟩

lemma Tails.weaken (ht : X.Tails c C u r l D ξ) {c' C' : ℝ}
    (h : c' ≤ c) (hC : 0 ≤ C) (h' : C ≤ C') : X.Tails c' C' u r l D ξ := by
  intro e he z hz
  have hle : C * Real.exp (-c*z) ≤ C' * Real.exp (-c'*z) :=
    mul_le_mul h' (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg h) (zero_le_one.trans hz)))
      (Real.exp_pos _).le (hC.trans h')
  obtain ⟨h₁,h₂⟩ := ht e he z hz
  exact ⟨fun i j hij hw => (h₁ i j hij hw).trans hle,fun p hp => (h₂ p hp).trans hle⟩

end Diagram

end TetrominoDeposition.Ages

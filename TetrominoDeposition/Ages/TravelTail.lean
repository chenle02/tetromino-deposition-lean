/-
Le Chen. Exponential failure for either signed displacement and score loss. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.TravelRepeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u a r k K D w σ t L m A B : ℝ} {i j : ℤ}

lemma travel_tail (h : LineInput.{v}) (hk : X.KernelInput) (hr : 0 ≤ r)
    (hc : 0 < k) (ht : 0 < t) (hD : 0 < D) (hw : 0 < w)
    (hs : X.TravelSteps u r σ k t L D w m) (n : ℕ) (y : ℤ) :
    X.law.real (X.travel 0 (n*r) u σ (n*(σ*m)-n*(k/4*w)) (n*((L+1)*D)) y)ᶜ ≤
      2*Real.exp (-(min (t*k/8) (k/4))*n) := by
  rw [travel_law hk le_rfl (mul_nonneg (Nat.cast_nonneg _) hr),two_mul]
  refine (travel_repeat h hk hr hc ht hD hw hs n _ _).trans
    (add_le_add (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_))
  · have hh := mul_le_mul_of_nonneg_right (min_le_left (t*k/8) (k/4))
      (Nat.cast_nonneg (α := ℝ) n)
    refine le_trans (le_of_eq ?_) (show -(t*k/8)*n ≤ _ by linarith only [hh])
    field_simp
    ring
  have hh := mul_le_mul_of_nonneg_right (min_le_right (t*k/8) (k/4))
    (Nat.cast_nonneg (α := ℝ) n)
  refine le_trans (le_of_eq ?_) (show -(k/4)*n ≤ _ by linarith only [hh])
  field_simp
  ring

end Diagram

end TetrominoDeposition.Ages

/-
Le Chen. Count the moment contributions at the rounding threshold. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.GridSites
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {n d p : ℕ} {I : Finset ℤ} {τ C : ℝ}

lemma radius_card (hn : 1 ≤ n) (hI : I ⊆ radius n) : (I.card : ℝ) ≤ 3*n := by
  have h : I.card ≤ 3*n := (Finset.card_le_card hI).trans (by
    rw [radius,Int.card_Icc]
    omega)
  exact_mod_cast h

lemma profile_round_scale (hd : 1 ≤ d) (hdn : d ≤ n) (hI : I ⊆ radius n)
    (hc : 0 ≤ C) (ht : 0 < τ) (ht1 : τ ≤ 1) (hr : Real.sqrt d ≤ Real.sqrt n * τ^3) :
    ((I.image (gridRound d)).card:ℝ) * (C * (d:ℝ)^2) ≤ 4*C * (Real.sqrt n * τ)^4 := by
  have hj : ((I.image (gridRound d)).card:ℝ) * d ≤ 4*n := by
    exact_mod_cast gridRound_card hd hdn hI
  have hl : (d:ℝ) ≤ (n:ℝ) * τ^4 := by
    have h := (Real.sqrt_le_iff.mp hr).2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← pow_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 (by decide))
      (Nat.cast_nonneg n))
  calc
    _ = (((I.image (gridRound d)).card:ℝ)*d) * d * C := by ring
    _ ≤ 4*(n:ℝ) * ((n:ℝ)*τ^4) * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul hj hl (Nat.cast_nonneg _) (by positivity)) hc
    _ = _ := by
      rw [mul_pow,show Real.sqrt n ^ 4 = (n:ℝ)^2 by
        rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (Nat.cast_nonneg n)]]
      ring

lemma walk_round_scale (hn : 1 ≤ n) (hI : I ⊆ radius n) (hc : 0 ≤ C)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hr : Real.sqrt d ≤ Real.sqrt n * τ^3)
    (hp : (n:ℝ)*τ^p ≤ 1) :
    (I.card:ℝ) * (Real.sqrt d ^ p * C) ≤ 3*C * (Real.sqrt n * τ)^p := by
  have hu : Real.sqrt d ≤ τ * (Real.sqrt n * τ) := by
    refine hr.trans ?_
    rw [show τ * (Real.sqrt n * τ) = Real.sqrt n * τ^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 (by decide))
      (Real.sqrt_nonneg n)
  calc
    _ ≤ 3*(n:ℝ) * ((τ*(Real.sqrt n*τ))^p * C) :=
      mul_le_mul (radius_card hn hI)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hu _) hc)
        (by positivity) (by positivity)
    _ = ((n:ℝ)*τ^p) * (3*C * (Real.sqrt n*τ)^p) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hp

end TetrominoDeposition.Gaussian

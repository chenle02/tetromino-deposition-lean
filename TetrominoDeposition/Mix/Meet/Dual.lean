/-
Le Chen. Proof of L:mix-a55, first part: the convex cost of a
displacement of a few widths, E:mix-54. One slope 1/B, B the scale at an earlier age, bounds
it by convexity, and E:mix-43 compares the two scales. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.MeetTarget
import TetrominoDeposition.Mix.ScoreSticky
import TetrominoDeposition.Shells.Dual.Values
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Meet

open Ages (Diagram)
open Shells.Dual (phi values phi_le bddAbove_values)

/-- Between two ages with the ratio u, the width grows less than u by the factor D. -/
lemma slow {A B R D u b : ℝ} (hB : 0 < B) (hA : 0 ≤ A) (hu : 0 < u) (hD : 0 ≤ D)
    (hr : A / B ≤ R * u^b) (h : R^2 * D ≤ u^(1-2*b)) : D * A^2 ≤ u * B^2 := by
  have h1 : A ≤ R * u^b * B := (div_le_iff₀ hB).mp hr
  have h2 : A^2 ≤ (R * u^b * B)^2 := pow_le_pow_left₀ hA h1 2
  have h3 : (u^b)^2 = u^(2*b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    congr 1
    push_cast
    ring
  calc D * A^2 ≤ D * (R * u^b * B)^2 := mul_le_mul_of_nonneg_left h2 hD
    _ = R^2 * D * (u^(2*b) * B^2) := by rw [mul_pow, mul_pow, h3]; ring
    _ ≤ u^(1-2*b) * (u^(2*b) * B^2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = u * B^2 := by
      rw [← mul_assoc, ← Real.rpow_add hu, show 1-2*b + 2*b = 1 by ring, Real.rpow_one]

/-- E:mix-54 for one displacement. B is the scale at the age t. -/
lemma dual_low {S : Type*} [MeasurableSpace S] (X : Diagram S) {t B q : ℝ} (ht : 0 < t)
    (hB : IsScale X t B) (hq : |q| ≤ B^2 / t) : phi X.speed q ≤ |q| / B := by
  obtain ⟨hc, -, he, -⟩ := sticky_speed X
  have hB0 : 0 < B := zero_lt_one.trans_le hB.1
  have hk : X.speed (1/B) - X.speed 0 = B / t := by
    rw [eq_div_iff ht.ne', mul_comm]
    exact hB.2
  have habs (p : ℝ) : X.speed |p| = X.speed p := by
    rcases abs_choice p with h | h
    · rw [h]
    · rw [h, (he p).1]
  -- convexity at zero
  have hz (s p : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
      X.speed (s*p) - X.speed 0 ≤ s * (X.speed p - X.speed 0) := by
    have := hc.2 (mem_univ p) (mem_univ 0) h0 (by linarith : 0 ≤ 1-s) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero] at this
    linarith
  have hmin (p : ℝ) : X.speed 0 ≤ X.speed p := by
    have := hc.2 (mem_univ p) (mem_univ (-p)) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul, (he p).1] at this
    rw [show (1/2:ℝ)*p + 1/2 * -p = 0 by ring] at this
    linarith
  refine phi_le fun p => ?_
  change p*q - (X.speed p - X.speed 0) ≤ |q| / B
  have hpq : p*q ≤ |p| * |q| := (le_abs_self _).trans_eq (abs_mul p q)
  rcases le_total |p| (1/B) with h | h
  · have h1 := mul_le_mul_of_nonneg_right h (abs_nonneg q)
    have h2 := hmin p
    rw [one_div_mul_eq_div] at h1
    linarith
  · have hp0 : 0 < |p| := (by positivity : 0 < 1/B).trans_le h
    have h1 := hz (1/B/|p|) |p| (by positivity) ((div_le_one hp0).mpr h)
    rw [div_mul_cancel₀ _ hp0.ne', hk, habs, div_mul_eq_mul_div, le_div_iff₀ hp0,
      one_div_mul_eq_div, le_div_iff₀ hB0] at h1
    have h2 := mul_le_mul_of_nonneg_left hq hp0.le
    have h3 : |p| * (B^2/t) = B / t * |p| * B := by ring
    have h4 : 0 ≤ |q| / B := by positivity
    linarith

end TetrominoDeposition.Mix.Meet

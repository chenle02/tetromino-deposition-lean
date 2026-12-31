/-
Le Chen. Monotonicity of the inverse scale and of its square over time. Book, Chapter 15:
since κ(x)/x is nondecreasing, w(t)/t is nonincreasing; in particular j w(t/j) ≥ w(t).
-/
module

public import TetrominoDeposition.Shells.Variables.Scales
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell.TwoProfiles

open Shells.Variables

variable {v B : ℝ → ℝ}

/-- κ(x)/x is nondecreasing on x > 0 for convex v. -/
lemma kappa_slope_mono (hv : ConvexOn ℝ univ v) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    kappa v x / x ≤ kappa v y / y := by
  have h := hv.secant_mono (a := 0) (mem_univ _) (mem_univ x) (mem_univ y) hx.ne'
    (hx.trans_le hxy).ne' hxy
  simpa [kappa] using h

/-- The identity t κ(1/B(t)) = B(t), read as κ(h)/h = B²/t at h = 1/B. -/
lemma slope_at_scale (hI : ∀ t, 0 < t → t * kappa v (1 / B t) = B t) {t : ℝ} (ht : 0 < t)
    (hB : 0 < B t) : kappa v (1 / B t) / (1 / B t) = B t ^ 2 / t := by
  have h := hI t ht
  have hk : kappa v (1 / B t) = B t / t := by field_simp; linarith
  rw [hk]; field_simp

/-- The scale is nondecreasing where it is positive. -/
lemma scale_mono (hv : ConvexOn ℝ univ v) (hI : ∀ t, 0 < t → t * kappa v (1 / B t) = B t)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (hBs : 0 < B s) (hBt : 0 < B t) : B s ≤ B t := by
  by_contra hlt
  push Not at hlt
  have hle : 1 / B s ≤ 1 / B t := one_div_le_one_div_of_le hBt hlt.le
  have hm := kappa_slope_mono hv (by positivity) hle
  rw [slope_at_scale hI hs hBs, slope_at_scale hI (hs.trans_le hst) hBt] at hm
  -- B s ^ 2 / s ≤ B t ^ 2 / t ≤ B t ^ 2 / s < B s ^ 2 / s
  have h1 : B t ^ 2 / t ≤ B t ^ 2 / s := div_le_div_of_nonneg_left (by positivity) hs hst
  have h2 : B t ^ 2 / s < B s ^ 2 / s := by
    apply div_lt_div_of_pos_right _ hs
    nlinarith
  linarith

/-- w(t)/t is nonincreasing, w = B². -/
lemma width_ratio_anti (hv : ConvexOn ℝ univ v) (hI : ∀ t, 0 < t → t * kappa v (1 / B t) = B t)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (hBs : 0 < B s) (hBt : 0 < B t) :
    B t ^ 2 / t ≤ B s ^ 2 / s := by
  have hle : 1 / B t ≤ 1 / B s :=
    one_div_le_one_div_of_le hBs (scale_mono hv hI hs hst hBs hBt)
  have hm := kappa_slope_mono hv (by positivity) hle
  rwa [slope_at_scale hI hs hBs, slope_at_scale hI (hs.trans_le hst) hBt] at hm

/-- The j pieces of duration t/j have widths summing to at least w(t). -/
lemma pieces_width (hv : ConvexOn ℝ univ v) (hI : ∀ t, 0 < t → t * kappa v (1 / B t) = B t)
    {t : ℝ} {j : ℕ} (ht : 0 < t) (hj : 1 ≤ j) (hBs : 0 < B (t / j)) (hBt : 0 < B t) :
    B t ^ 2 ≤ j * B (t / j) ^ 2 := by
  have hjpos : (0:ℝ) < j := by exact_mod_cast hj
  have hs : 0 < t / j := div_pos ht hjpos
  have hst : t / j ≤ t := div_le_self ht.le (by exact_mod_cast hj)
  have h := width_ratio_anti hv hI hs hst hBs hBt
  rw [div_le_div_iff₀ ht hs] at h
  have h2 : B t ^ 2 * t ≤ (j * B (t / j) ^ 2) * t := by
    calc B t ^ 2 * t = (B t ^ 2 * (t / j)) * j := by field_simp
      _ ≤ (B (t / j) ^ 2 * t) * j := mul_le_mul_of_nonneg_right h hjpos.le
      _ = (j * B (t / j) ^ 2) * t := by ring
  exact le_of_mul_le_mul_right h2 ht

end TetrominoDeposition.Cell.TwoProfiles

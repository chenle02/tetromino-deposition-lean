/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Gains/RealSum.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.Series

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.Gains

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical

universe u

/-- Nonnegative price gains with a finite extended-real estimate have
a genuine summable series. This also covers a zero bound. -/
lemma price_sum {b : ℝ} (hb : 0 ≤ b) {g : ℤ → ℝ} (hg : ∀ i, 0 ≤ g i)
    (ht : (∑' i : ℤ, ENNReal.ofReal (g i)) ≤ ENNReal.ofReal b) :
    Summable g ∧ ∑' i, g i ≤ b := by
  have hf : (∑' i : ℤ, ENNReal.ofReal (g i)) ≠ ⊤ :=
    (lt_of_le_of_lt ht ENNReal.ofReal_lt_top).ne
  have hs : Summable g := by
    simpa only [ENNReal.toReal_ofReal, hg] using ENNReal.summable_toReal hf
  rw [← ENNReal.ofReal_tsum_of_nonneg hg hs] at ht
  exact ⟨hs,(ENNReal.ofReal_le_ofReal_iff hb).mp ht⟩

/-- Absorb the bounded level and all redraw levels into one constant.
The order of the quantifiers keeps it independent of the moment scale. -/
lemma combine {lam C J c D : ℝ}
    (hl : 0 < lam) (hl₁ : lam < 1) (hC : 0 < C)
    (hJ : 0 < J) (hc : 0 < c) (hD : 1 ≤ D) :
    ∃ L : ℝ, 0 < L ∧ ∀ S : ℝ, 0 ≤ S → ∀ A : ℝ → ℝ≥0∞,
      (∀ h : ℝ, 1 ≤ h → A h ≤ ENNReal.ofReal
        (C * S * Real.exp (C * h^(1-lam)))) →
      32 * A 32 + 32 * (∑' m : ℕ, (2:ℝ≥0∞)^m * ∑' j : ℕ,
        if 32 * (2:ℝ)^m ≤ D * 2^j then
          ENNReal.ofReal (J * Real.exp (-c * ((2:ℝ)^j)^(1-lam/2))) * A (D * 2^j)
        else 0) ≤ ENNReal.ofReal (L * S) := by
  obtain ⟨K,hK,h⟩ := weighted_series hl hl₁ hC hJ hc hD
  refine ⟨32 * (C * Real.exp (C * (32:ℝ)^(1-lam)) + K),by positivity,?_⟩
  intro S hS A ha
  have hj := h S hS (fun j => A (D * 2^j))
    (fun j => ha _ (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (by norm_num))))
  rw [← mul_add]
  refine le_trans (mul_le_mul_right (add_le_add (ha 32 (by norm_num)) hj) 32) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show (32:ℝ≥0∞) = ENNReal.ofReal 32 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end TetrominoDeposition.Sh.UprightSpatial.Moments.Gains

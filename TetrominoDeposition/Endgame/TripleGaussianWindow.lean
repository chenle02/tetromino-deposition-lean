/-
Le Chen. The integer window and the rounded spatial radius. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleGaussianTarget
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.Conversion

open Gaussian

variable {b : ℕ → ℝ} {p c d : ℝ} {n : ℕ}

/-- Use the same set of sites when applying the spatial estimate. -/
lemma sites (b : ℕ → ℝ) (d : ℝ) (n : ℕ) :
    radius (Offers.window b d n) ⊆ radius (Doubling.radius b d n) := by
  have h : Offers.window b d n ≤ Doubling.radius b d n := Nat.floor_le_ceil _
  intro i hi
  exact Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hi; omega)

/-- The threshold depends on the spatial estimate and the scale alone. -/
lemma reaches (hp : 0 < p) (hc : 0 < c) (hd : 0 < d)
    (hb : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ p ≤ b n) {n₀ : ℕ} (h₀ : 1 ≤ n₀) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) ∧ 1 ≤ b n ∧ n₀ ≤ Doubling.radius b d n := by
  have ht := (tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hb, eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop ((n₀ : ℝ) / c))] with n h hn ht'
  have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₂ : (n₀ : ℝ) ≤ b n :=
    ((div_le_iff₀' hc).mp ht').trans h
  have h₃ : 1 ≤ b n := (show (1 : ℝ) ≤ n₀ by exact_mod_cast h₀).trans h₂
  refine ⟨h₁, h₃, ?_⟩
  have h₄ : (n₀ : ℝ) ≤ (Doubling.radius b d n : ℝ) := calc
    _ ≤ b n := h₂
    _ ≤ b n ^ 2 := by nlinarith only [h₃]
    _ ≤ (n : ℝ) ^ d * b n ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow h₁ hd.le)
    _ ≤ _ := Nat.le_ceil _
  exact_mod_cast h₄

lemma sqrt_radius (hn : 1 ≤ (n : ℝ)) (hb : 1 ≤ b n) (hd : 0 < d) :
    Real.sqrt (Doubling.radius b d n) ≤ 2 * (n : ℝ) ^ (d / 2) * b n := by
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn
  have h : 1 ≤ (n : ℝ) ^ d * b n ^ 2 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn hd.le) (one_le_pow₀ hb)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    (Doubling.radius b d n : ℝ) ≤ (n : ℝ) ^ d * b n ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (zero_le_one.trans h)).le
    _ ≤ 4 * ((n : ℝ) ^ d * b n ^ 2) := by linarith only [h]
    _ = _ := by
      rw [mul_pow, mul_pow, sq ((n : ℝ) ^ (d / 2)), ← Real.rpow_add hn', add_halves]
      ring

end TetrominoDeposition.Endgame.Triple.Conversion

/-
Le Chen. From full mass bounds and weight exchange to a uniform comparison of the full price
values x. On one table and horizon n^(1+ζ), X05 and X12 give |x(l) − x(h)| ≤ C n^(−c)
uniformly over allowed lists. Outer measure and measurability do not enter here.
-/
module

public import TetrominoDeposition.Gaussian.FlatMixedTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Gaussian

open Graphical Cell

universe u

namespace FlatProof

/-- On the common table `I` and horizon `n^(1+ζ)`, the full price values of
two allowed lists differ by at most `C n^(−c)` for one `c, C > 0` and all
large `n`. Uses X05 for `0 ≤ z.x` and `z.x ≤ C₁ n^(c/2)` and `|1 − z.y|`,
and X12 for `|x₁ y₂ − y₁ x₂|`. -/
lemma x_diff_bound {W : ℕ → ℝ} {I : Ordered.Table} {ρ ζ g : ℝ}
    (hF : FlatSide.FullMass W I ρ ζ g) (hU : Ordered.UniformExchange W I ρ ζ g) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ l h : Ordered.Offers, l.allowed n (W n) g → h.allowed n (W n) g →
        |(I n ((n : ℝ) ^ (1 + ζ)) ρ l).x - (I n ((n : ℝ) ^ (1 + ζ)) ρ h).x| ≤
          C * (n : ℝ) ^ (-c) := by
  obtain ⟨hpow, c, C₀, hc, hC₀, hclose⟩ := hF
  obtain ⟨C₁, hC₁, hmassev⟩ := hpow (c / 2) (by positivity)
  obtain ⟨γ, hγ, hex⟩ := hU
  refine ⟨min (c / 2) γ, 2 * C₁ * C₀ + 18, lt_min (by positivity) hγ, by positivity, ?_⟩
  filter_upwards [hmassev, hclose, hex, eventually_ge_atTop 1] with n hm hc_ev hex_ev hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hnR
  have hd_c : min (c / 2) γ ≤ c / 2 := min_le_left _ _
  have hd_g : min (c / 2) γ ≤ γ := min_le_right _ _
  have rpow_c : (n : ℝ) ^ (-(c / 2)) ≤ (n : ℝ) ^ (-(min (c / 2) γ)) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [hd_c])
  have rpow_g : (n : ℝ) ^ (-γ) ≤ (n : ℝ) ^ (-(min (c / 2) γ)) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [hd_g])
  intro l h hl hh
  obtain ⟨hx1, hx1u⟩ := hm l hl
  obtain ⟨hx2, hx2u⟩ := hm h hh
  have hy1 := hc_ev l hl
  have hy2 := hc_ev h hh
  have hex2 := (hex_ev l h hl hh).2
  set N : ℝ := (n : ℝ) ^ (1 + ζ)
  set x₁ := (I n N ρ l).x
  set x₂ := (I n N ρ h).x
  set y₁ := (I n N ρ l).y
  set y₂ := (I n N ρ h).y
  have hterm₁ : |x₁ * (1 - y₂)| ≤ (C₁ * (n : ℝ) ^ (c / 2)) * (C₀ * (n : ℝ) ^ (-c)) := by
    rw [abs_mul, abs_of_nonneg hx1]
    exact mul_le_mul hx1u hy2 (abs_nonneg _) (by positivity)
  have hterm₂ : |x₂ * (1 - y₁)| ≤ (C₁ * (n : ℝ) ^ (c / 2)) * (C₀ * (n : ℝ) ^ (-c)) := by
    rw [abs_mul, abs_of_nonneg hx2]
    exact mul_le_mul hx2u hy1 (abs_nonneg _) (by positivity)
  have hprod : (C₁ * (n : ℝ) ^ (c / 2)) * (C₀ * (n : ℝ) ^ (-c)) =
      (C₁ * C₀) * (n : ℝ) ^ (-(c / 2)) := by
    rw [mul_mul_mul_comm, ← Real.rpow_add hn0]
    congr 2
    ring
  rw [hprod] at hterm₁ hterm₂
  have hid : x₁ - x₂ = (x₁ * y₂ - y₁ * x₂) + (x₁ * (1 - y₂) - x₂ * (1 - y₁)) := by ring
  have habs : |x₁ - x₂| ≤ |x₁ * y₂ - y₁ * x₂| + (|x₁ * (1 - y₂)| + |x₂ * (1 - y₁)|) := by
    rw [hid]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    simpa [sub_eq_add_neg] using abs_add_le (x₁ * (1 - y₂)) (-(x₂ * (1 - y₁)))
  have hex2' : |x₁ * y₂ - y₁ * x₂| ≤ 18 * (n : ℝ) ^ (-γ) := hex2
  calc |x₁ - x₂|
      ≤ 18 * (n : ℝ) ^ (-γ) + ((C₁ * C₀) * (n : ℝ) ^ (-(c / 2)) + (C₁ * C₀) * (n : ℝ) ^ (-(c / 2))) := by
        linarith only [habs, hex2', hterm₁, hterm₂]
    _ ≤ 18 * (n : ℝ) ^ (-(min (c / 2) γ)) +
          ((C₁ * C₀) * (n : ℝ) ^ (-(min (c / 2) γ)) + (C₁ * C₀) * (n : ℝ) ^ (-(min (c / 2) γ))) := by
        exact add_le_add (mul_le_mul_of_nonneg_left rpow_g (by norm_num))
          (add_le_add (mul_le_mul_of_nonneg_left rpow_c (by positivity))
            (mul_le_mul_of_nonneg_left rpow_c (by positivity)))
    _ = (2 * C₁ * C₀ + 18) * (n : ℝ) ^ (-(min (c / 2) γ)) := by ring

end FlatProof

end TetrominoDeposition.Gaussian

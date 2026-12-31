/-
Le Chen. L:mix-bins from its inputs. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CostTarget
public import TetrominoDeposition.Mix.Bins.Lower
public import TetrominoDeposition.Mix.Bins.Upper
import TetrominoDeposition.Mix.PathCost.Tilted

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace TetrominoDeposition.Mix.Bins

open Ages (Diagram)
open Shells.Dual (phi values)

universe v

/-- **L:mix-bins**, E:mix-52. -/
theorem uniformBins (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v})
    (HD : UniformDisplacement.{v}) (HJ : UniformLongJoins.{v}) (HM : UniformTiltedMean.{v})
    (HB : UniformTiltedBound.{v}) : UniformBins.{v} := by
  intro D ξ hD hξ
  obtain ⟨C₁, c₁, M₁, r₁, hC₁, hc₁, hM₁, hr₁, h₁⟩ := lower HS HP HB hD hξ
  obtain ⟨C₂, c₂, ν, M₂, r₂, hC₂, hc₂, hν, hM₂, hr₂, h₂⟩ :=
    upper HS HP (PathCost.uniformCostTilted HS HP HD) HM HJ hD hξ
  obtain ⟨P₀, r₃, hP₀, hr₃, h₃⟩ := growth HS HP (Q := D + 2) (by linarith)
  let ν₀ := min ν 1
  have hν₀ : 0 < ν₀ := lt_min hν one_pos
  refine ⟨C₁ + C₂ + 1, min c₁ c₂, ν₀, max M₁ M₂, max r₁ (max r₂ r₃), by linarith,
    lt_min hc₁ hc₂, hν₀, min_le_right _ _, hM₁.trans (le_max_left _ _),
    hr₁.trans (le_max_left _ _), fun S _ X r A M e z₁ z₂ hr hM hA he hz => ⟨fun q hq => ?_, ?_⟩⟩
  · have hsl := h₃ S X r A (((le_max_right _ _).trans (le_max_right _ _)).trans hr) hA
    have hA0 := hsl.A_pos
    have hr0 := hsl.r_pos
    have hx : |q * r / A ^ 2| ≤ D + 2 := by
      rw [abs_div, abs_mul, abs_of_pos hr0, abs_of_pos (show 0 < A ^ 2 by positivity),
        div_le_iff₀ (by positivity)]
      calc |q| * r ≤ (D + 2) * (A ^ 2 / r) * r := mul_le_mul_of_nonneg_right hq hr0.le
        _ = _ := by field_simp
    have h := hsl.bdd hx
    rwa [show q * r / A ^ 2 * A ^ 2 / r = q by field_simp] at h
  · have g₁ := h₁ S X r A M e z₁ z₂ ((le_max_left _ _).trans hr) ((le_max_left _ _).trans hM)
      hA he hz
    have g₂ := h₂ S X r A M e z₁ z₂ (((le_max_left _ _).trans (le_max_right _ _)).trans hr)
      ((le_max_right _ _).trans hM) hA he hz
    have hM1 : 1 ≤ M := hM₁.trans ((le_max_left _ _).trans hM)
    have t₁ : M ^ ν₀ ≤ M := by
      calc M ^ ν₀ ≤ M ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (min_le_right _ _)
        _ = M := Real.rpow_one M
    have t₂ : M ^ ν₀ ≤ M ^ ν := Real.rpow_le_rpow_of_exponent_le hM1 (min_le_left _ _)
    have t₀ : 0 ≤ M ^ ν₀ := Real.rpow_nonneg (by linarith) _
    set R := Real.exp (-(min c₁ c₂ * M ^ ν₀))
    have hR : 0 < R := Real.exp_pos _
    have e₁ : Real.exp (-(c₁ * M)) ≤ R :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul (min_le_left _ _) t₁ t₀ hc₁.le))
    have e₂ : Real.exp (-(c₂ * M ^ ν)) ≤ R :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul (min_le_right _ _) t₂ t₀ hc₂.le))
    refine (measureReal_mono fun ω hω => ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add (g₁.trans (mul_le_mul_of_nonneg_left e₁ hC₁.le))
        (g₂.trans (mul_le_mul_of_nonneg_left e₂ hC₂.le))).trans (by linarith)))
    by_contra hn
    rw [mem_union, not_or] at hn
    exact hω fun x y hx hy => ⟨not_not.1 hn.1 x y hx hy, not_not.1 hn.2 x y hx hy⟩

/-- L:mix-bins as the unit C6 states it. -/
theorem binsSupply : BinsSupply.{v} := uniformBins

end TetrominoDeposition.Mix.Bins

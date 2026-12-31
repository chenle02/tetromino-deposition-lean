/-
Le Chen. Uniform penalized shortfall before the scale ratio estimates. Book, Chapter 15
(E:fixed-shortfall).
-/
module

public import TetrominoDeposition.Cell.ScaleShortfallProduct
public import TetrominoDeposition.Cell.ShortfallSupplyClosure
public import TetrominoDeposition.Cell.ShortfallClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Graphical

universe u

/-- Fix the penalty threshold using only the radius-one probability.
The convex weight and both gains then precede the choice of output radius. -/
theorem scaleShortfallSupply : ScaleShortfallSupply.{u} := by
  intro α hα v B hB hf ht hm
  have hdiv := hB.2.2.2.1
  have inputs := shortfallSupply.{u} α v B hα hdiv hf.1 ht hm
  obtain ⟨δ, t₁, p, hδ, _, hp, hlow⟩ := conditionalShortfall.{u} α hα B inputs
  obtain ⟨t₀, C, c, _, hc, hdir⟩ := hf.1
  have hp' := hp 1 le_rfl
  have hρ : 0 < p 1 / 2 := by positivity
  let U := max 1 (C / (p 1 / 2) / c)
  have hU : 1 ≤ U := le_max_left _ _
  have hu := zero_lt_one.trans_le hU
  have hcost : C * Real.exp (-(c * U)) ≤ p 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm,
      ← div_le_iff₀ hρ]
    have h := (div_le_iff₀ hc).mp (show C / (p 1 / 2) / c ≤ U from le_max_right _ _)
    linarith [Real.add_one_le_exp (c * U)]
  let θ := (δ / 2) / (U + δ)
  have hθ : 0 < θ := by unfold θ; positivity
  have hsum : 0 < U + δ := by positivity
  have hθ' : θ ≤ 1 := (div_le_iff₀ hsum).mpr (by linarith)
  have he : θ * (U + δ) = δ / 2 := div_mul_cancel₀ _ hsum.ne'
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hdiv.eventually (eventually_ge_atTop 2))
  refine ⟨δ/2, θ/2, by positivity, by positivity, ?_⟩
  intro A hA
  refine ⟨(p 1 / 2) ^ (Shortfall.indices 1 A).card, max 1 (max T (max t₀ t₁)),
    pow_pos hρ _, le_max_left _ _, ?_⟩
  intro Ω _ P _ N M hw t htime
  obtain ⟨hT', h₀, h₁⟩ := (show T ≤ (t : ℝ) ∧ t₀ ≤ (t : ℝ) ∧ t₁ ≤ (t : ℝ) by
    simpa only [max_le_iff] using (le_max_right 1 _).trans htime)
  apply ScaleShortfall.product hw (hT _ hT') hA hρ
  intro z
  have hs := shifted_inputs hw z
  have hl := hlow Ω P _ _ hs
  rw [(hdir Ω P _ _ hs).1] at hl
  exact ScaleShortfall.one_block hw t z hθ hθ' he (hl 1 le_rfl t h₁)
    (((hdir Ω P N M hw).2.1 t h₀ z U hU).trans hcost)

end TetrominoDeposition.Cell

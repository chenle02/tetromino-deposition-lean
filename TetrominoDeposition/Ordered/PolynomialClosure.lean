module

public import TetrominoDeposition.Ordered.Error
public import TetrominoDeposition.Ordered.DeterminantClosure

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {n L H d ε η c M S D R C q θ γ : ℝ} {m b J : ℕ}

/-- Conditional uniform exchange after all finite estimates for the
single experiments have been supplied at the required power scales. -/
theorem conditionalPolynomial : ConditionalPolynomial := by
  refine ⟨weight_parameters, ?_⟩
  intro L H hl hh
  obtain ⟨ε, hε, he, htail⟩ := tolerance hl
  refine ⟨ε, hε, he, ?_⟩
  intro b C q d hb hC hq hd hd'
  obtain ⟨θ, ht, hk, htH, γ, hg, hgd, hgL⟩ := tuning hl hh hb hC hq hd
  refine ⟨θ, ht, hk, γ, hg, ?_⟩
  intro n m η c M S D R _ hc hM hS hD h
  have hp := boost h.base h.radii_hi ht htH b
  have hv := saving h.base h.radii_lo hb h.blocks ht hgL
  have hz := exception_bound h.base hg hgd hd' hc hM hS h.volume h.envelope h.total
    h.discarded h.shell (htail n h.base m h.radii_lo)
  have hbnd := bulk_bound h.base hg hgd ht hS h.total hz hp hv
  have hr := loss_product h.base hg hgd hS h.total h.restored
  refine ⟨hp, ?_⟩
  intro O X F A _ _ _ _ τ Q ν ρ _ _ _ _ l r T rad a h₁ h₂ h₃ hf hx
  obtain ⟨hl, hfull⟩ := conditionalDeterminant O X F A τ Q ν ρ m b ε η c M S D R C q θ
    l r T rad a hb h.blocks hε.le he.le hc hM hS hD hC hq ht hk h₁ h₂ h₃ hf hx
  have hn : 0 ≤ n^(-γ) := Real.rpow_nonneg (zero_le_one.trans h.base) _
  exact ⟨hl.trans (by linarith), hfull.trans (by linarith)⟩

end TetrominoDeposition.Ordered

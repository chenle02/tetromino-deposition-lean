/-
Le Chen. Pass from the full-block estimate to cuts at the chosen scales. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.BlockClosure
public import TetrominoDeposition.Gaussian.CutStep
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ : Law} [IsProbabilityMeasure μ] {D : ℝ≥0} {δ β : ℝ}

/-- One common threshold and constant, chosen before the walk and the
offers. The length d is exactly the rounded block length m times l. -/
lemma replacement_data (hδ : 0 < δ) (hd : δ ≤ 1/2) (hD : 0 < D)
    (hp : ProfileInput μ) (hmix : Mixed μ δ) (hsq : Squares μ δ D)
    (hb : 0 < β) (hu : β < min (δ/4) (1/4)) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      let τ := (n:ℝ)^(-β/300)
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ n ∧ 0 < τ ∧ τ ≤ 1 ∧ Real.sqrt d ≤ Real.sqrt n * τ^3 ∧
        cutBound μ D n d τ (C * ((d:ℝ)/n) * τ) := by
  obtain ⟨C,N,hc,hn,h⟩ :=
    conditionalBlockReplacement μ δ D hδ hd hD hp hmix hsq β hb hu
  obtain ⟨M,_,hs⟩ := block_scale hδ hd hb hu
  refine ⟨C,max N M,hc,hn.trans (le_max_left _ _),?_⟩
  intro n hn' τ
  have hn₁ := (le_max_left _ _).trans hn'
  have hpos : 0 < (n:ℝ) := Nat.cast_pos.mpr (hn.trans hn₁)
  let l := ⌊(n:ℝ) ^ (1-β) + 1/2⌋₊
  let m := ⌈((l:ℝ)/n) ^ (-(1:ℝ)/2)⌉₊
  obtain ⟨hl,hm,hfit,_,ht,ht1,hr,_⟩ := hs n ((le_max_right _ _).trans hn')
  refine ⟨m*l,Nat.mul_pos hm hl,hfit,ht,ht1,?_,?_⟩
  · rw [mul_comm (Real.sqrt n),← div_le_iff₀ (Real.sqrt_pos.mpr hpos),← Real.sqrt_div (Nat.cast_nonneg _),
      Nat.cast_mul,mul_div_assoc]
    exact hr
  intro J hJ hj g c
  obtain ⟨_,hi,he⟩ := h n hn₁ J hJ hj g c
  rw [integral_prod_symm _ hi] at he
  rw [Nat.cast_mul (α := ℝ≥0), Nat.cast_mul (α := ℝ), mul_div_assoc (m:ℝ) (l:ℝ)]
  exact he

end TetrominoDeposition.Gaussian

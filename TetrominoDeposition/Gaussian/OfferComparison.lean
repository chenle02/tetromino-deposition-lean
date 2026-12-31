/-
Le Chen. Compare maxima on the original window with an explicit logarithmic cost. Book,
Chapter 16. The comparison follows sections 32 and 38 of the all-sticky draft directed by
James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.GridComparison
public import TetrominoDeposition.Gaussian.RoundError
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ : Law} [IsProbabilityMeasure μ] {D : ℝ≥0} {C : ℝ} {p : ℕ}

lemma offer_comparison (hp : ProfileInput μ) (D : ℝ≥0) (hc : 0 < C) (hp' : p ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ (ν : Law) [IsProbabilityMeasure ν], Walk ν D →
      ∀ {n d : ℕ} {τ : ℝ}, 1 ≤ d → d ≤ n → 0 < τ → τ ≤ 1 →
      Real.sqrt d ≤ Real.sqrt n * τ^3 → (n:ℝ)*τ^p ≤ 1 →
      cutBound μ D n d τ (C * ((d:ℝ)/n) * τ) →
      ∀ (I : Finset ℤ) (hI : I.Nonempty), I ⊆ radius n → ∀ f : ℤ → ℝ,
        |(∫ X, offered I hI f X ∂μ) - (∫ X, offered I hI f X ∂ν)| ≤
          (A + 2 * Real.log (3*(n:ℝ))) * (Real.sqrt n * τ) := by
  obtain ⟨B,hB,hb⟩ := profile_round_error hp
  let M := ∫ z : ℝ, |z|^p ∂gaussianReal 0 D
  have hm : 0 ≤ M := integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  refine ⟨B + 3*C + (1+3*M),by positivity,?_⟩
  intro ν _ hw n d τ hd hdn ht ht1 hr hpow hcut I hI hi f
  have h₁ := hb hd hdn hi ht ht1 hr hI f
  have h₂ := grid_comparison hp hw hcut hc ht hd hdn hI hi (gridOffer I d f)
  have h₃ := walk_round_error hw hd hdn hi ht ht1 hr hp' hpow hI f
  refine (compare_bridge h₁ h₂ h₃).trans_eq ?_
  unfold M
  ring

end TetrominoDeposition.Gaussian

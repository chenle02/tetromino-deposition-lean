/-
Le Chen. A slab that can be changed on every nearly best path to a site. Book, Chapter 15 (in
the proof of L:fixed-count). Statement only.
-/
module

public import TetrominoDeposition.Cell.SiteReturnTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical SpatialTest Slab Rate

universe u

/-- The k slabs lie below the time r, and the site i is at their bottom. If the
tests about (r,i) pass, every continuation from the time r that is at i after k
slabs, with total score within h of the best from its own start, has a slab that
can be changed. The starting site x 0 is not fixed. The regular region runs from
r down to time zero. Here δ = c₀ b³, h^P ≤ kℓ ≤ 2h^P and r ≤ 5h^P. -/
def SiteSlab (α : unitInterval) : Prop :=
  ∃ (I : ℝ → ℝ) (η c₀ C₃ C₅ : ℝ), RateBasics.{u} α I ∧ 0 < η ∧ η < 1 ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧
    1 ≤ C₃ ∧ 1 ≤ C₅ ∧
    ∀ om : ℝ, 0 < om → om < 1 → ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P →
    ∀ L C₄ : ℝ, 1 ≤ L → 1 ≤ C₄ →
    ∃ c₁ K c C H : ℝ, 0 < c₁ ∧ 1 ≤ K ∧ 0 < c ∧ 1 ≤ C ∧ 1 ≤ H ∧
    ∀ h : ℝ, H ≤ h → ∃ (b : ℝ) (w ℓ k : ℕ), Lengths I (1/4) η L C h b w ℓ ∧
      h^P ≤ k * ℓ ∧ (k:ℝ) * ℓ ≤ 2 * h^P ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
      let v := velocity μ N (marks ∘ M) 0
      let δ := c₀ * b^3
      ∀ r : Time, ((k * ℓ : ℕ) : Time) ≤ r → (r:ℝ) ≤ 5 * h^P → ∀ i : ℤ,
      ∃ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField)
        (W : ℕ → ℤ → ℤ → Set ClockField),
        Redraw.TestList μ N M r i om c₁ K c h lev u z (fun _ => univ) F ∧
        (∀ j < k, ∀ x y : ℤ, |(y:ℝ) - x| ≤ δ * ℓ →
          IsLocal (box (level r ℓ j) ℓ x (C₃ * ℓ)) (W j x y) ∧
          SiteReturn.Wins (W j x y) v (level r ℓ (j+1)) ℓ x y w b) ∧
        ∀ᵐ ω ∂μ, fieldOf (N ω) (M ω) ∉ Redraw.failed r (fun _ => univ) F →
          Smooth (N ω) (M ω) r r i (C₄ * h^P) h C₅ ∧
          ∀ x q : ℕ → ℤ, x k = i → Chain (N ω) (M ω) r ℓ k h (x 0) x q →
            (∀ j ≤ k, |(x j : ℝ) - i| ≤ C₅ * (k * ℓ + h)) ∧
            ∃ j < k,
              SiteReturn.Suitable μ N M I (W j (x j)) v (level r ℓ (j+1)) ℓ (x j) w b C₃ (δ * ℓ) ω ∧
              |(x (j+1) : ℝ) - x j| ≤ δ * ℓ ∧ (q j : ℝ) ≤ (v + δ) * ℓ

/-- The producer: the paths, the region, and the test of one slab start. -/
def SiteSlabSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → SlabPath.{u} α → SlabRegion.{u} α →
    ∀ I : ℝ → ℝ, RateBasics.{u} α I → SiteReturn.{u} α I → SiteSlab.{u} α

end TetrominoDeposition.Cell

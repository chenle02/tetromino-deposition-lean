/-
Le Chen. A single division of the median ramp. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMarkedTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- Conditional on the ramp and range inputs at the chosen level.
The constant precedes H and works simultaneously for all divisions.
The parent cap is M, the child scale is S₁ and its cap is B. -/
def StripDivision : Prop :=
  ∀ D₀ C₀ : ℝ, 1 ≤ D₀ → 1 ≤ C₀ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ᶠ H : ℝ in atTop,
      let A := base H
      let R := periodRatio H
      ∀ (j n W L K : ℕ) (T s l : Time),
        0 < T → 0 < j → 0 < n → (j:Time)*s = T → (n:Time)*l = s →
        (n:ℝ) = A^2000 → (j:ℝ)*n ≤ R →
        A^300 ≤ 2*(L:ℝ)+1 → (K:ℝ) ≤ R^10 →
        ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
          MarkedClocks α ρ frames flags →
          ∀ (v : ℝ → ℝ) (r u ν : ℝ) (b : Bool) (m z q π S S₁ M w₀ w₁ : ℝ),
            let B := A^2*S₁
            let Y := recordScore T u ∘ tape
            let G := rampTail b m z q ∘ recordScore T u
            let X := G ∘ tape
            let t := fun i : ℕ => (i:Time)*s
            let a := fun i (k : ℕ) => t i + (k:Time)*l
            0 < z → 8 ≤ q → 0 < π → 0 < S → 0 < S₁ →
            B ≤ 2*S → (j:ℝ)*n*S₁^2 ≤ 4*S^2 → M < z/q →
            0 < w₁ → w₁ ≤ W → 0 ≤ w₀ → R^4*w₀ < (K:ℝ)*W →
            rampMoment ρ X z q π D₀ S →
            sideMass ρ Y b m ((1-2/q)*z) ≤ D₀*π →
            sideMass ρ Y b m ((1-3/q)*z) ≤ D₀*π →
            (∀ i < j, childChanges ρ α T (t i) s u b m z q M R π D₀ S) →
            (∀ i < j, ∀ k < n, childChanges ρ α T (a i k) l u b m z q B R π D₀ S) →
            (∀ x ∈ shifts L,
              let Z := fun i => G ∘ slideRecord (t i) s (x*(W:ℤ)) ∘ tape
              (∑ i ∈ Finset.range j, ∫ f, (X f - Z i f)^2 ∂ρ) ≤
                D₀*A^(-(590:ℝ))*S^2*π) →
            (∃ F : Set Film, MeasurableSet F ∧ ρ.real F ≤ R^(-(12000:ℝ))*π ∧
              ∀ f ∉ F, partitionControl (frames f) (marks (flags f)) v r u ν
                C₀ A R S₁ w₁ w₀ T l (j*n)) →
            childEnergy ρ tape G s l j n ≤ C*A^(-(10:ℝ))*π*S^2

end TetrominoDeposition.Cell

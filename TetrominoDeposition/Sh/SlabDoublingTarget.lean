/-
Le Chen. T:sh-order. The second derivative of the mean height at slope zero
doubles with the age, up to a power, for a move reward ρ in [0,1]. Book, Chapter 20. Statement
only.
-/
module

public import TetrominoDeposition.Sh.TwoSlabsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell Endgame

universe u

/-- |R_{2t} - 2 R_t| ≤ K t^(-δ) b(t)³ at all integers t ≥ t₁, for every clock space with the two
tails. The constants come before the clock space. -/
def ResponseDoubling (ρ v : ℝ) (b : ℝ → ℝ) (C c t₀ : ℝ) (ν : Gaussian.Law) : Prop :=
  ∃ δ K t₁ : ℝ, 0 < δ ∧ 0 < K ∧
    OnTails.{u} ρ v b C c t₀ t₁ fun _ _ P N t =>
      |slabResponse ρ v ν P N (2 * (t : Time)) - 2 * slabResponse ρ v ν P N t| ≤
        K * (t : ℝ) ^ (-δ) * b t ^ 3

/-- Unit W8. The law σ returns after a slab, ν is that of the walk, and the last hypothesis is the
conclusion of W3 for σ and ν. -/
def SlabDoubling : Prop :=
  ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ (v : ℝ) (b : ℝ → ℝ) (A C c t₀ : ℝ), 1 ≤ A → 0 < C → 0 < c →
    SlabScale b A t₀ →
    ∀ (σ : Gaussian.Law) [IsProbabilityMeasure σ], Offers.Pinned σ → Oscillation σ →
      SlabInvariant.{u} ρ σ →
    ∀ (ν : Gaussian.Law) [IsProbabilityMeasure ν] (D : ℝ≥0), 0 < D → Gaussian.Walk ν D →
      Oscillation ν →
    ∀ d d₀ ε e : ℝ, 0 < ε → ε < d₀ → d₀ < d → 5 * ε < e →
      Offers.Compare (fun n => b n) d e (fun _ => σ) ν →
        ResponseDoubling.{u} ρ v b C c t₀ ν

end TetrominoDeposition.Sh

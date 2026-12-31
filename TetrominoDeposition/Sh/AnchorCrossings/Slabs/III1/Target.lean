/-
Le Chen. III.1, one-scale connection from two directional choices. Book, Chapter 20.
Adapted from Ring.Join.Directions, with reward one for either move. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.PartsTarget
public import TetrominoDeposition.Sh.PathTarget
public import TetrominoDeposition.Sh.AnchorInverseTarget
public import TetrominoDeposition.Cell.SplitCopies

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set
namespace TetrominoDeposition.Sh.Crossing.Slab
open Graphical Shells

universe u

/-- Two choices of input site and realized square reward at the fixed
output zero. A common independent uniform suffices. At interaction one
the marks are all true almost surely. -/
def Directions (v : ℝ) (B : ℝ → ℝ) : Prop :=
  ∃ c C t₁ : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : Time, t₁ ≤ (t : ℝ) →
    ∃ F : Bool → Cell.Catalogue × ℝ → ℤ × ℤ,
      (∀ τ, Measurable (F τ)) ∧
      (∀ τ x x' θ, Cell.atCut t x = Cell.atCut t x' → F τ (x, θ) = F τ (x', θ)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits) (U : Ω → ℝ),
        MarkedClocks 1 P N M → HasLaw U (volume.restrict (Icc (0:ℝ) 1)) P →
        IndepFun (fun ω => (N ω, M ω)) U P →
        let Z := fun τ ω => (F τ ((N ω, Cell.marks (M ω)), U ω)).1
        let Q := fun τ ω => (F τ ((N ω, Cell.marks (M ω)), U ω)).2
        (∀ᵐ ω ∂P, ∀ τ, (Q τ ω : ℝ) ∈ valuesAt 1 (N ω) (M ω) 0 t (Z τ ω) 0) ∧
        ∀ τ : Bool, Integrable (fun ω => (Z τ ω : ℝ)) P ∧
          c * B t ^ 2 ≤ (if τ then 1 else -1) * ∫ ω, (Z τ ω : ℝ) ∂P ∧
          let E := fun ω => Real.exp (c * (|(Z τ ω : ℝ)| / B t ^ 2 +
            max 0 ((t : ℝ) * v - Q τ ω) / B t))
          Integrable E P ∧ ∫ ω, E ω ∂P ≤ C

/-- The selector uses the same zero-tilt speed and width as ShortAt. -/
def DirectionSupply : Prop :=
  ∀ (g : ℝ → ℝ) (S : Variables.Scales), Cuts.Speed.{u} g → S.Physical g →
    Directions.{u} (g 0) S.B

/-- P:sh-paths III.1, one-scale part, retaining the choice for longer joins. -/
def FromDirections : Prop := AnchorInverseScale.{u} → DirectionSupply.{u} ∧ ShortJoin.{u}

end TetrominoDeposition.Sh.Crossing.Slab

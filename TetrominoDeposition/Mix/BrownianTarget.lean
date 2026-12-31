/-
Le Chen. Existence of Brownian motion with continuous paths, statement only. Used by the
Brownian model at α = 0 of T:mix-order, Book, Chapter 1.
-/
module

public import Mathlib.Probability.BrownianMotion.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Mix

universe u

/-- Every process with the finite-dimensional laws of Brownian motion has a version on
its own space, jointly measurable, with every path continuous and equal to zero at time
zero. A version agrees at each fixed time almost surely. No probability assumption is
written because the laws imply it. -/
def ContinuousVersion : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ),
    IsPreBrownianReal X P →
      ∃ W : Ω → ℝ≥0 → ℝ, Measurable W ∧ (∀ ω, Continuous (W ω) ∧ W ω 0 = 0) ∧
        ∀ t, (fun ω => W ω t) =ᵐ[P] X t

/-- For every index type there are independent standard Brownian motions on one space in
the given universe, with every path continuous and equal to zero at time zero. -/
def BrownianFamily : Prop :=
  ∀ ι : Type, ∃ (S : Type u) (_ : MeasurableSpace S) (P : Measure S),
    IsProbabilityMeasure P ∧ ∃ W : S → ι → ℝ≥0 → ℝ, Measurable W ∧
      (∀ ω i, Continuous (W ω i) ∧ W ω i 0 = 0) ∧
      iIndepFun (fun i ω => W ω i) P ∧ ∀ i, IsBrownianReal (fun t ω => W ω i t) P

/-- Unit E1. Continuous versions, and independent families of Brownian motions. -/
def BrownianExistence : Prop := ContinuousVersion.{u} ∧ BrownianFamily.{u}

end TetrominoDeposition.Mix

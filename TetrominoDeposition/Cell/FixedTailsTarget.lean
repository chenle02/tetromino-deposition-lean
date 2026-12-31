/-
Le Chen. First tails and transfer to the two fixed tail estimates. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalTestTarget
public import TetrominoDeposition.Endgame.LocalInputs

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical Endgame

universe u

/-- The two flat events at one deterministic age and terminal site.
All winning starts, including ties, are covered. -/
def flatRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Counts) (M : Ω → Bits) (v : ℝ) (s : Time) (y : ℤ) (a b : ℝ) : ℝ :=
  P.real {ω | a < |height (N ω) (M ω) s y 0 - (s:ℝ)*v|} +
    P.real {ω | missed .start y b (N ω) (M ω) s 0}

/-- Before comparison of the first allowance to B, the thresholds use
K and K/h. There is no upper bound on K here. -/
def FirstFlatTails (α : unitInterval) : Prop :=
  ∃ η c C : ℝ, 0 < η ∧ 0 < c ∧ 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      let v := velocity P N (marks ∘ M) 0
      let d := Real.sqrt (α:ℝ)
      ∀ (t : Time) (h K : ℝ), 1 ≤ (α:ℝ)*t → 0 < d*h → d*h ≤ 1 → 1 ≤ d*K →
        directionTests P N M v t η h K →
        ∀ s : Time, s ≤ t → ∀ (y : ℤ) (z : ℝ), 1 ≤ z →
          flatRisk P N M v s y (z*K) (z*K/h) ≤ C * Real.exp (-(c*z))

/-- Remaining allowance input. At the physical slope 1/B the three tests
hold with an allowance between 2B and LB. Only K may vary with the space. -/
def FixedTests (α : unitInterval) (B : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ L t₀ : ℝ, 2 ≤ L ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      let v := velocity P N (marks ∘ M) 0
      let d := Real.sqrt (α:ℝ)
      ∀ t : Time, t₀ ≤ (t:ℝ) →
        1 ≤ (α:ℝ)*t ∧ 0 < B t ∧ d*(1/B t) ≤ 1 ∧
        ∃ K : ℝ, 2*B t ≤ K ∧ K ≤ L*B t ∧ 1 ≤ d*K ∧
          directionTests P N M v t η (1/B t) K

/-- Fixed estimates with common constants before the realization, plus
the existing predicates for directions and the local calculation. -/
def FixedTailBounds (α : unitInterval) (v : ℝ → ℝ) (B : ℝ → ℝ) : Prop :=
  DirectionBounds.{u} α v B ∧
  ∃ t₀ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      IntervalPenalty P N M (v 0) B t₀ C c ∧
      (∀ t : Time, t₀ ≤ (t:ℝ) → ∀ s : Time, s ≤ t → ∀ (y : ℤ) (z : ℝ), 1 ≤ z →
        flatRisk P N M (v 0) s y (z*B t) (z*(B t)^2) ≤ C * Real.exp (-(c*z))) ∧
      ∀ D : LocalData Ω, D.N = N → D.A = M → D.v = v 0 →
        (∀ n : ℕ, D.B n = B n) → FlatTails P D

def FixedTailBridge : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → PhysicalAllowance.{u} α →
    FirstFlatTails.{u} α ∧
    ∀ v B : ℝ → ℝ,
      (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
        velocity P N (marks ∘ M) = v) →
      FixedTests.{u} α B → FixedTailBounds.{u} α v B

end TetrominoDeposition.Cell

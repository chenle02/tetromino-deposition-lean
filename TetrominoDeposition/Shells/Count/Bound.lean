/-
Le Chen. Quantifiers for the local test and uniform exterior bound. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Moment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)

open Variables (Scales)

/-- Use an arbitrary independent variable for the additional data.
The measurable path event is chosen before the finite family. -/
def Uniform.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (μ : Measure AxisZ) (v r B W C : ℝ) (p D : ℕ)
    (K : ℝ≥0∞) (G : Centre → Set AxisZ) : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (N : ℝ) (b : AxisZ × Y → Rewards), MeasurableRewards b →
    ∃ E : Centre → Set (AxisZ × Y), ReadsEvidence v N r B W C b E ∧
      ∀ (I : Type) [Fintype I] (z : I → Centre), Packed N r W D z → Exterior r W z b →
        (∀ᵐ w ∂P.prod ν, Reached N (f w.1) (b (f w.1,w.2))) →
        Moment (μ.prod ν) r W p K G E z

/-- Choose the test independently of packing, additional data,
problems, horizon and family. The bound and threshold can use D. -/
def Estimate.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (μ : Measure AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∀ C : ℝ, 10 ≤ C → ∀ p : ℕ, 0 < p → ∀ ξ : ℝ, 0 < ξ →
    ∃ G : ℝ → Centre → Set AxisZ, ∀ D : ℕ, ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ᶠ r : ℝ in atTop, Tests μ r (S.W r) ξ (G r) ∧
        Uniform.{u} P f μ v r (S.B r) (S.W r) C p D K (G r)

end TetrominoDeposition.Shells.Count

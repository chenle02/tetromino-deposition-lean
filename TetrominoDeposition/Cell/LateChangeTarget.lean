/-
Le Chen. The two-source change when the tests pass, combined with redraw. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LateRecoveryTarget
public import TetrominoDeposition.Cell.RedrawTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Redraw

universe u

/-- A common two-source winner and, for each site, tests and successful
choices covering the far counted event on which all active tests pass. -/
def LateSiteChange {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → Counts) (M : Ω → Bits) (t s : Time) (y a : ℤ)
    (h η ω c₀ K c A B : ℝ) : Prop :=
  let d := FixedCount.budget A h
  let far := fun i => {w | (d:ℤ) < |i - cut (N w) (marks (M w)) t s y a|}
  ∃ W : Ω → ℤ, AEMeasurable W μ ∧
    (∀ᵐ w ∂μ, total (N w) (marks (M w)) t s y a (W w) =
      ((best (N w) (marks (M w)) t y a : ℝ) : WithBot ℝ)) ∧
    ∀ i : ℤ, ∃ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ)
      (G F : ℕ → Set ClockField) (S : Fin d → Set Ω),
      TestList μ N M s i ω c₀ K c h lev u z G F ∧
      (∀ q, NullMeasurableSet (S q) μ) ∧
      (far i ∩ counted N M t s y a i h ∩
          {w | fieldOf (N w) (M w) ∉ failed s G F} =ᵐ[μ] ⋃ q, S q) ∧
      ∀ q, μ (S q) ≤ ENNReal.ofReal (A * Real.exp (A * h^(1-η))) *
        μ (far i ∩ {w | Contact (N w) (marks (M w)) t s y a (B*h)} ∩
          {w | |i - W w| ≤ (d:ℤ)})

/-- Choose the test constants before increasing the budget A to
include the prefactor in RedrawCost. The gate then uses this same A. -/
def LateChange (α : unitInterval) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ ω : ℝ, 0 < ω → ω < η/10 →
    ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P → ∃ c₀ K c A₀ : ℝ,
      0 < c₀ ∧ 1 ≤ K ∧ 0 < c ∧ 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∃ B H : ℝ,
      1 ≤ B ∧ 1 ≤ H ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
        ∀ t : Time, 1 ≤ (t:ℝ) → ∀ n : ℕ, 1 ≤ n → ∀ h : ℝ, H ≤ h →
          ∀ s : Time, 3 * h^P < (s:ℝ) → s ≤ t → ∀ a : ℤ,
            LateSiteChange μ N M t s n a h η ω c₀ K c A B

/-- Supply the input from the successful changes. -/
def LateChangeSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → RedrawCost.{u} α → LateChange.{u} α → LateRecovery.{u} α

end TetrominoDeposition.Cell

/-
Le Chen. Two-source recovery at fixed price and launch time. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PairedContactsTarget
public import TetrominoDeposition.Cell.FixedRecoveryTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply

universe u

/-- Sitewise estimates at s = t − r > 3 h^P. One two-source winner
works for every i after the successful changes return to the original
law. Failures retain the same i and the same far-from-cut gate. -/
def LateSiteRecovery {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → Counts) (M : Ω → Bits) (t s : Time) (y a : ℤ) (h η ω A B D c : ℝ) : Prop :=
  let d := FixedCount.budget A h
  let k := fun w => cut (N w) (marks (M w)) t s y a
  let far := fun i => {w | (d:ℤ) < |i - k w|}
  let E := fun x => {w | Contact (N w) (marks (M w)) t s y a x}
  let hit := fun i x => E x ∩ {w | ((best (N w) (marks (M w)) t y a - x : ℝ) : WithBot ℝ) ≤
    total (N w) (marks (M w)) t s y a i}
  ∃ W : Ω → ℤ, AEMeasurable W μ ∧
    (∀ᵐ w ∂μ, total (N w) (marks (M w)) t s y a (W w) =
      ((best (N w) (marks (M w)) t y a : ℝ) : WithBot ℝ)) ∧
    ∀ i : ℤ, ∃ (S : Fin d → Set Ω) (F : Set Ω),
      (∀ q, NullMeasurableSet (S q) μ) ∧ NullMeasurableSet F μ ∧
      (far i ∩ hit i h =ᵐ[μ] (⋃ q, S q) ∪ F) ∧
      (∀ q, μ (S q) ≤ ENNReal.ofReal (A * Real.exp (A * h^(1-η))) *
        μ (far i ∩ E (B*h) ∩ {w | |i - W w| ≤ (d:ℤ)})) ∧
      μ F ≤ ENNReal.ofReal A * ∑' l : ℕ, (if h ≤ D * 2^l then
        ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ) * (1-ω)))) *
          μ (far i ∩ hit i (D * 2^l)) else 0)

/-- The per-site changes and the counted redraw, before summing over
sites, prices or launch times. No measurability of S or F in s is used. -/
def LateRecovery (α : unitInterval) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ ω : ℝ, 0 < ω → ω < η/10 →
    ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P → ∃ A B D c H : ℝ,
      1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ D ∧ 0 < c ∧ 1 ≤ H ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
        ∀ t : Time, 1 ≤ (t:ℝ) → ∀ n : ℕ, 1 ≤ n → ∀ h : ℝ, H ≤ h →
          ∀ s : Time, 3 * h^P < (s:ℝ) → s ≤ t → ∀ a : ℤ,
            LateSiteRecovery μ N M t s n a h η ω A B D c

/-- The late recursion, including the sites near the cut. -/
def LateRecoverySupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → LateRecovery.{u} α → LateContactRecursion.{u} α

end TetrominoDeposition.Cell

/-
Le Chen. Counting on success: a slab before the observation is changed, and the new winner
locates the counted site. Book, Chapter 15 (in the proof of L:fixed-count). Statement only.
-/
module

public import TetrominoDeposition.Cell.SiteSlabTarget
public import TetrominoDeposition.Cell.FixedRecoveryTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Redraw FixedCount

universe u

/-- One winner W at the time s serves every site i. If i is counted at h and the
tests about (s + R, i) pass, one of at most budget A h choices of a change applies.
Each choice costs at most A exp(A h^(1−η)). It places W within the budget of i, and
the count at h is at most the count at B h plus the budget. The gate reads the clocks
after a time p ≥ s + R. The searches with t − s < 2h^P are left out. -/
def SiteChange (α : unitInterval) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ om : ℝ, 0 < om → om < 1 → ∃ P₀ : ℝ, 1 ≤ P₀ ∧
    ∀ P : ℝ, P₀ ≤ P → ∃ c₁ K c A B H : ℝ,
      0 < c₁ ∧ 1 ≤ K ∧ 0 < c ∧ 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ H ∧
    ∀ h : ℝ, H ≤ h → ∃ R : Time, (R:ℝ) ≤ 2 * h^P ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
      ∀ t s : Time, s ≤ t → (s:ℝ) ≤ 3 * h^P → 2 * h^P ≤ (t:ℝ) - s → ∀ y : ℤ,
        let U := fun x w => sites (N w) (marks (M w)) t s y x
        let Z := fun x w => count (N w) (marks (M w)) t s y x
        let d := budget A h
        ∃ W : Ω → ℤ, AEMeasurable W μ ∧ (∀ᵐ w ∂μ, W w ∈ U 0 w) ∧
          ∀ i : ℤ, ∃ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField)
            (S : Fin d → Set Ω),
            TestList μ N M (s + R) i om c₁ K c h lev u z (fun _ => univ) F ∧
            (∀ q, NullMeasurableSet (S q) μ) ∧
            (∀ᵐ w ∂μ, (i ∈ U h w ∧ fieldOf (N w) (M w) ∉ failed (s + R) (fun _ => univ) F) ↔
              ∃ q, w ∈ S q) ∧
            ∀ p : Time, s + R ≤ p → ∀ G : Set ClockField, MeasurableSet G → ∀ (j : ℕ) (q : Fin d),
              FixedCount.charge μ (gate N M p G ∩ S q) (Z h) 0 j ≤
                ENNReal.ofReal (A * Real.exp (A * h^(1-η))) *
                  FixedCount.charge μ (gate N M p G ∩ {w | |i - W w| ≤ (d : ℤ)}) (Z (B*h)) d j

/-- The only input is the slab. The comparison of scores is part of the proof. -/
def SiteChangeSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → SiteSlab.{u} α → SiteChange.{u} α

end TetrominoDeposition.Cell

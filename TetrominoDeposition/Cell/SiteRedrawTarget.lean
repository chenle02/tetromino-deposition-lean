/-
Le Chen. The cost of a local failure before the observation, for one source. Book, Chapter 15
(in the proof of L:fixed-count). Statement only.
-/
module

public import TetrominoDeposition.Cell.FixedRecoveryTarget
public import TetrominoDeposition.Cell.RedrawTarget
public import TetrominoDeposition.Cell.RangeCoverTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Redraw FixedCount

universe u

/-- The site i is counted at the time s and some test of a list about (r,i) fails,
where s ≤ r ≤ t and r − s ≤ h^Q. This event is a union of pieces, one for each
level l and each of at most budget A 2^l slots. On a piece some site counted at the
allowance D 2^l lies within budget A 2^l of i, and the count at h is at most the
count at D 2^l plus that budget. The gate reads the clocks after a time p ≥ r. -/
def SiteRedraw (α : unitInterval) : Prop :=
  ∀ om : ℝ, 0 < om → om < 1 → ∀ c₀ K c Q : ℝ, 0 < c₀ → 1 ≤ K → 0 < c → 1 ≤ Q →
    ∃ A D c' : ℝ, 1 ≤ A ∧ 1 ≤ D ∧ 0 < c' ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
      ∀ t r s : Time, s ≤ r → r ≤ t → ∀ (y i : ℤ) (h : ℝ), 1 ≤ h → (r:ℝ) - s ≤ h^Q →
      ∀ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField),
        TestList μ N M r i om c₀ K c h lev u z (fun _ => univ) F →
        let U := fun x w => sites (N w) (marks (M w)) t s y x
        let Z := fun x w => count (N w) (marks (M w)) t s y x
        let m := fun l : ℕ => budget A ((2:ℝ)^l)
        ∃ S : (l : ℕ) → Fin (m l) → Set Ω,
          (∀ l q, NullMeasurableSet (S l q) μ) ∧
          (∀ᵐ w ∂μ, (i ∈ U h w ∧ fieldOf (N w) (M w) ∈ failed r (fun _ => univ) F) ↔
            ∃ l, h ≤ D * 2^l ∧ ∃ q, w ∈ S l q) ∧
          ∀ p : Time, r ≤ p → ∀ G : Set ClockField, MeasurableSet G → ∀ j l : ℕ,
            h ≤ D * 2^l → ∀ q,
              FixedCount.charge μ (gate N M p G ∩ S l q) (Z h) 0 j ≤
                ENNReal.ofReal (A * Real.exp (-c' * ((2:ℝ)^l)^(1-om))) *
                  FixedCount.charge μ (gate N M p G ∩ {w | ∃ k ∈ U (D * 2^l) w, |i - k| ≤ (m l : ℤ)})
                    (Z (D * 2^l)) (m l) j

/-- The redraw uses the range of the remaining scores below a box. -/
def SiteRedrawSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → RangeCover.{u} α → SiteRedraw.{u} α

end TetrominoDeposition.Cell

/-
Le Chen. The first part of a maximizing path traced backwards: its displacement and its reward
on the last r units, with the cover of the failure by local tests. Statement only. Book,
Chapter 15 (L:power-segment, E:power-motion, E:power-segment-cover).
-/
module

public import TetrominoDeposition.Cell.LocalCoverTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical SpatialTest

universe u

namespace Traced

/-- E:power-motion fails on some maximizing path into (i,t) from flat heights.
Such a path is at a site z at time t − r when the passage from (t − r, z) is
finite and completes the flat height at (t, i). Its displacement on the last r
units is z − i and its reward there is the passage value q. The speed v is
given. -/
def Strayed (n : Counts) (B : Bits) (v : ℝ) (t r : Time) (i : ℤ) (δ : ℝ) : Prop :=
  let H := flow realStep n (marks B) 0 (initialLine 0)
  ∃ z q : ℤ, passage n (marks B) (t-r) t z i = (q : WithBot ℤ) ∧ H (t-r) z + q = H t i ∧
    (δ * r < |(z:ℝ) - i| ∨ δ * r < |(q:ℝ) - v * r|)

end Traced

open Traced

/-- L:power-segment. The power D₂ is chosen first. Then the constants of the
plain bound, before the age, the length, the site, the tolerance and the clock
space. Then, for each om, the constants of the cover: the j-th test reads the
last C R units within C R of i, where R = 2^j r, and does not depend on the
clock space. -/
def PowerSegment (α : unitInterval) : Prop :=
  ∃ D₂ : ℝ, 0 < D₂ ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ t r : Time, 1 ≤ r → r ≤ t → ∀ (i : ℤ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        let v := velocity P N (marks ∘ B) 0
        P {ω | Strayed (N ω) (B ω) v t r i δ} ≤
          ENNReal.ofReal (C * Real.exp (-(c * δ^D₂ * r)))) ∧
    ∀ om : ℝ, 0 < om → om < 1 → ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ t r : Time, 1 ≤ r → r ≤ t → ∀ (i : ℤ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      let R := fun j : ℕ => (2:ℝ)^j * r
      ∃ F : ℕ → Set ClockField, (∀ j, IsLocal (box t (C * R j).toNNReal i (C * R j)) (F j)) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
          let v := velocity P N (marks ∘ B) 0
          (∀ᵐ ω ∂P, Strayed (N ω) (B ω) v t r i δ → ∃ j, fieldOf (N ω) (B ω) ∈ F j) ∧
          ∀ j, P.real {ω | fieldOf (N ω) (B ω) ∈ F j} ≤
            C * (1 + R j)^C * Real.exp (-(c * δ^D₂ * (R j)^(1 - om)))

/-- The producer: the slope bounds and the local cover of the spatial
differences are its hypotheses. -/
def SegmentFromCover : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → PriceSlopes.{u} α → LocalCover.{u} α → PowerSegment.{u} α

end TetrominoDeposition.Cell

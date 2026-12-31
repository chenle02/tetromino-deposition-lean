/-
Le Chen. T:sh-order, I11b. P:sh-bar-count A2, two free times. Book, Chapter 20.
L:tt-free-times in Chapter 16. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosTarget
public import TetrominoDeposition.Shells.Free.Estimate

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright

open Graphical Shells Shells.Variables

universe u

/-- Both endpoints are free in the closed slab, on either face. An
empty piece and a single paid decision can each have zero duration. -/
def FreeSegment (S : Scales) (e : Time) (s : ℝ) (z i j : ℤ)
    (n : Counts) (p : History) : Prop :=
  path n p.first p.last p ∧ inside e s p.first p.last ∧
    p.start ∈ Free.bin S s z i ∧ p.finish ∈ Free.bin S s z j

/-- The attained maximum after exponentiation. The score is paid
reward less flat drift, with no offers. A missing path gives zero. -/
def FreeMaximum (S : Scales) (v rate : ℝ) (e : Time) (s : ℝ) (z i j : ℤ)
    (n : Counts) (w : ℝ) : Prop :=
  IsGreatest (insert 0 ((fun p => Real.exp (rate * (centred v p / S.B s))) ''
    {p | FreeSegment S e s z i j n p})) w

/-- P:sh-count A2 with the tail of D. The same reader and rate serve every threshold, including
negative levels. -/
def FreeTimes (S : Scales) (v : ℝ) : Prop :=
  ∃ C c₁ c₂ rate c s₁ : ℝ, 1 ≤ C ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < rate ∧ rate < c₁ ∧
    0 < c ∧ S.t₀ ≤ s₁ ∧ ∀ s : ℝ, s₁ ≤ s → ∀ (e : Time) (z i j : ℤ),
      ∃ Z : Counts → ℝ, Measurable Z ∧ (∀ n, 0 ≤ Z n) ∧
        (∀ n m, regular n → regular m →
          (∀ x (t : Time), e ≤ t → (t : ℝ) ≤ (e : ℝ)+s → (ring n x t ↔ ring m x t)) →
          Z n = Z m) ∧
        (∀ n, good n → FreeMaximum S v rate e s z i j n (Z n)) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          (∀ h : ℝ, P.real {ω | Real.exp (rate*h) ≤ Z (N ω)} ≤
            min 1 (C * Real.exp (-c₁*h-c₂*|(i:ℝ)-j|))) ∧
          Integrable (Z ∘ N) P ∧
          (∫ ω, Z (N ω) ∂P) ≤ C * Real.exp (-c*|(i:ℝ)-j|)

end TetrominoDeposition.Sh.Upright

namespace TetrominoDeposition.Sh

open Shells.Variables

/-- A2 uses the fixed-start penalty, the physical scale and the
connection on one scale. There is no counting or insertion premise. -/
def UprightFreeTimes.{u} : Prop :=
  UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g → 0 ≤ g 0 →
    Upright.FixedTails.{u} (g 0) S.B → Upright.OneScale.{u} (g 0) S →
    Upright.FreeTimes.{u} S (g 0)

end TetrominoDeposition.Sh

/-
Le Chen. The three tests and the simultaneous path penalty in physical units. Book, Chapters
14, 15 and 16.
-/
module

public import TetrominoDeposition.Ages.AgeTarget
public import TetrominoDeposition.Cell.DirectionTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables

universe u

/-- Every earlier cut at once. The terminal interval is deterministic.
The witness is a realized ordinary reward at the given pair of sites. -/
def testExcess {Ω : Type*} (N : Ω → Counts) (M : Ω → Bits) (v : ℝ)
    (t : Time) (h K z : ℝ) (i j : ℤ) : Set Ω :=
  {ω | ∃ r : Time, r ≤ t ∧ ∃ y ∈ Icc i j, ∃ x q : ℤ,
    q ∈ weightsAt (N ω) (marks (M ω)) r t x y ∧
    z*K < (q:ℝ) - ((t:ℝ) - r)*v + (h/2)*|(x:ℝ) - y|}

/-- At zero slope one choice of the test constants supplies both the
curvature inequality and the two estimates used for the first allowance. -/
def PhysicalAllowance (α : unitInterval) : Prop :=
  ∃ η A c C : ℝ, 0 < η ∧ 0 < A ∧ 0 < c ∧ 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      let v := velocity P N (marks ∘ M)
      let d := Real.sqrt (α:ℝ)
      ∀ (t : Time) (h K : ℝ), 1 ≤ (α:ℝ)*t → 0 < d*h → d*h ≤ 1 → 1 ≤ d*K →
        directionTests P N M (v 0) t η h K →
          (t:ℝ) * kappa v (h/4) ≤ A*K ∧
          ∀ z : ℝ, 1 ≤ z →
            (∀ i j : ℤ, i ≤ j → (j:ℝ) - i ≤ K/h →
              P.real (testExcess N M (v 0) t h K z i j) ≤ C * Real.exp (-(c*z))) ∧
            (∀ s : Time, s ≤ t → ∀ y : ℤ,
              P.real {ω | z*K < (s:ℝ)*v 0 - scoreFromZero N (marks ∘ M) .output 0 y s ω}
                ≤ C * Real.exp (-(c*z)))

/-- Only the existing primitive input for the sticky path test is assumed. -/
def PhysicalTestBridge : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → ∀ a ∈ Ioc (0:ℝ) (1/4),
    Ages.TestInput.{u} α a → PhysicalPathTest.{u} α ∧ PhysicalAllowance.{u} α

end TetrominoDeposition.Cell

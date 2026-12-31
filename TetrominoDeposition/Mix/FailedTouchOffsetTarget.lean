/-
Le Chen. For unit B1 of plan (c), statement only: E:mix-22 with offsets. The failed local test
may sit at a given distance from the change of colour and end below the cut. Book, Chapter 19,
L:mix-a14, E:mix-22.
-/
module

public import TetrominoDeposition.Mix.FailedTouchTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)

/-- E:mix-22 for one offset. The test F of the radius 2^L is read at the site k + x, where k is
the change of colour at the cut r, in the box that ends when the sticky time r - v is left. At
each fixed site it fails with probability at most q. The allowance h is that of the contact alone.
The constants depend on the exponent alone, so they are free of the offsets x and v. -/
def FailedTouchOffset.{v} : Prop :=
  ∀ om : ℝ, 0 < om → om < 1 → ∃ A D c : ℝ, 1 ≤ A ∧ 1 ≤ D ∧ 0 < c ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ) (r : Time), 0 < r → (r : ℝ) ≤ T →
      ∀ m : ℕ, 1 ≤ m → ∀ (a : ℤ) (h : ℝ), 0 ≤ h → ∀ (x : ℤ) (v : Time), v ≤ r →
        ∀ (L : ℕ) (q : ℝ), 0 ≤ q →
        ∀ F : (i : ℤ) → Set (closeSites i ((2 ^ L : Time) : ℝ) → Time → ℕ × ℝ),
          (∀ i, MeasurableSet (F i)) →
          (∀ i, X.law.real (boxFails X (2 ^ L) (r - v) F i) ≤ q) →
          X.law {ω | ω ∈ touches X T r m a h ∧
              ω ∈ boxFails X (2 ^ L) (r - v) F (touchCut X T r m a ω + x)} ≤
            ENNReal.ofReal (A * q) * X.law (touches X T r m a (h + D * 2 ^ L)) +
            ENNReal.ofReal A * ∑' l : ℕ, if L < l then
              ENNReal.ofReal (Real.exp (-(c * (2:ℝ) ^ ((l:ℝ) * (1 - om))))) *
                X.law (touches X T r m a (h + D * 2 ^ l)) else 0

/-- The only input is the spatial test. -/
def FailedTouchOffsetSupply.{v} : Prop := UniformRange.{v} → FailedTouchOffset.{v}

end TetrominoDeposition.Mix

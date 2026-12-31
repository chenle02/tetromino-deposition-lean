/-
Le Chen. Statement only: a contact with a failed local test costs
only contacts at the same price with a larger allowance. Book, Chapter 19, E:mix-22
(L:mix-a14, L:mix-n-g02, step 5).
-/
module

public import TetrominoDeposition.Mix.SetGainSplitTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The local test F i fails at the site i: it reads the box of duration and radius R that ends
when the sticky time r is left. -/
def boxFails (R r : Time) (F : (i : ℤ) → Set (closeSites i R → Time → ℕ × ℝ)) (i : ℤ) : Set S :=
  {ω | boxInput (eClocks X) (sNoise X) (closeSites i R) (r - R) r ω ∈ F i}

/-- Contact at the price √α a, where the allowance is h and the difference of the continuations
of the two sites at the change of colour. -/
def roughContact (T r : ℝ) (m : ℕ) (a : ℤ) (h : ℝ) : Set S :=
  {ω | let k := touchCut X T r m a ω
    ω ∈ touches X T r m a (h + |X.score 0 r 0 k ω - X.score 0 r 0 (k + 1) ω|)}

/-- E:mix-22. The test F of the radius 2^L is read at the change of colour, and at each fixed site
it fails with probability at most q. The sum pays for the tests that control the replacement of
the box, at the radii above 2^L. The constants depend on the exponent alone. -/
def FailedTouch.{v} : Prop :=
  ∀ om : ℝ, 0 < om → om < 1 → ∃ A D c : ℝ, 1 ≤ A ∧ 1 ≤ D ∧ 0 < c ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ) (r : Time), 0 < r → (r : ℝ) ≤ T →
      ∀ m : ℕ, 1 ≤ m → ∀ (a : ℤ) (h : ℝ), 0 ≤ h → ∀ (L : ℕ) (q : ℝ), 0 ≤ q →
        ∀ F : (i : ℤ) → Set (closeSites i ((2 ^ L : Time) : ℝ) → Time → ℕ × ℝ),
          (∀ i, MeasurableSet (F i)) → (∀ i, X.law.real (boxFails X (2 ^ L) r F i) ≤ q) →
          X.law {ω | ω ∈ roughContact X T r m a h ∧
              ω ∈ boxFails X (2 ^ L) r F (touchCut X T r m a ω)} ≤
            ENNReal.ofReal (A * q) * X.law (touches X T r m a (h + D * 2 ^ L)) +
            ENNReal.ofReal A * ∑' l : ℕ, if L < l then
              ENNReal.ofReal (Real.exp (-(c * (2:ℝ) ^ ((l:ℝ) * (1 - om))))) *
                X.law (touches X T r m a (h + D * 2 ^ l)) else 0

/-- The only input is the spatial test. -/
def FailedTouchSupply.{v} : Prop := UniformRange.{v} → FailedTouch.{v}

end TetrominoDeposition.Mix

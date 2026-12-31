/-
Le Chen. Statements only: the gain of one more site for an arbitrary set
of prices, with a constant common to all positive fractions, and its two remaining inputs.
Book, Chapter 19 (L:mix-n-g02).
-/
module

public import TetrominoDeposition.Mix.PriceTarget
public import TetrominoDeposition.Mix.BridgeTarget
public import TetrominoDeposition.Mix.LocalTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- U_m(p) = E (X_m - p)⁺ at the sticky age T. -/
def priceCall (T : ℝ) (m : ℕ) (p : ℝ) : ℝ := ∫ ω, max (priceGap X T m ω - p) 0 ∂X.law

/-- What one more site adds at the price √α a. -/
def callGain (T : ℝ) (m : ℕ) (a : ℤ) : ℝ :=
  priceCall X T (m + 1) (X.d * a) - priceCall X T m (X.d * a)

/-- The event C_m: some site at the age T/2 lies on a best path from 0 and on a best path from m.
Two best paths that meet later in the search have a common continuation, so this says that they
can meet by half of the time. -/
def canMeet (T : ℝ) (m : ℕ) : Set S :=
  {ω | ∃ (i : ℤ) (q r : ℝ), X.HasScore (T/2) (T/2) 0 i 0 ω q ∧ X.HasScore (T/2) (T/2) 0 i m ω r ∧
    X.score 0 T 0 0 ω = X.score 0 (T/2) 0 i ω + q ∧ X.score 0 T 0 m ω = X.score 0 (T/2) 0 i ω + r}

/-- The gap X_m is one of the prices √α a with a in A. -/
def gapIn (T : ℝ) (m : ℕ) (A : Set ℤ) : Set S := {ω | ∃ a ∈ A, priceGap X T m ω = X.d * a}

/-- L:mix-n-g02, E:mix-n-g02-2. The constant depends on the error alone: neither on the fraction,
the age and the distance nor on the set of prices. The age is at least one in physical time. -/
def UniformSetGain.{v} : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ξ : ℝ, 0 < ξ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), X.α ≤ T → ∀ m : ℕ, 1 ≤ m →
      (∀ a : ℤ, 0 ≤ callGain X T m a) ∧ Summable (callGain X T m) ∧
      ∀ A : Set ℤ,
        ξ * (X.law.real (canMeet X T m ∩ gapIn X T m A) - ε) ≤ X.d * ∑' a : A, callGain X T m a

/-- The sites within the real distance R of i. -/
def closeSites (i : ℤ) (R : ℝ) : Set ℤ := {z | |(z : ℝ) - i| ≤ R}

/-- The local tests of L:mix-cover and L:mix-a12 at slope one, in the form of the library's
`Cell.RangeCover`, in sticky units. If at the age t the flat score within n sites of i differs by
more than 2n from the score at i, one of the tests fails. The e-th test reads the box of duration
and radius 2^e n that ends at the age t. The constants come before the fraction, and the tests
come before the clock space. -/
def UniformRange.{v} : Prop :=
  ∀ om : ℝ, 0 < om → om < 1 → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ α : unitInterval, 0 < (α : ℝ) → ∀ (t : Time) (i : ℤ) (n : ℕ), 1 ≤ n →
      let R : ℕ → Time := fun e => 2 ^ e * n
      ∃ F : (e : ℕ) → Set (closeSites i (R e) → Time → ℕ × ℝ), (∀ e, MeasurableSet (F e)) ∧
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α →
          let box : (e : ℕ) → Set S := fun e =>
            {ω | boxInput (eClocks X) (sNoise X) (closeSites i (R e)) (t - R e) t ω ∈ F e}
          (∀ᵐ ω ∂X.law, (∃ j : ℤ, |j - i| ≤ n ∧
            2 * (n : ℝ) < |X.score 0 t 0 j ω - X.score 0 t 0 i ω|) → ∃ e, ω ∈ box e) ∧
          ∀ e, X.law.real (box e) ≤ C * Real.exp (-(c * (R e : ℝ) ^ (1 - om)))

/-- The unit B5: the gain from the time near a tie (E:mix-5, the result of B2) and the local
tests. The return and exclusion tests of A6 enter only through the first input. -/
def SetGainSupply.{v} : Prop :=
  UniformTouchTime.{v} → UniformRange.{v} → UniformSetGain.{v}

end TetrominoDeposition.Mix

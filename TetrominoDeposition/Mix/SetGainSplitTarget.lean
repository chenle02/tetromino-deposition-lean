/-
Le Chen. L:mix-n-g02 in two halves that meet in E:mix-n-g02-7, where the
changing launch has been removed and only the time near a tie is left. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.SetGainTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The event A_p of the book at the price p = √α a: two best paths can meet by half of the time,
and the gap is within one sticky unit of the price. -/
def meetNear (T : ℝ) (m : ℕ) (a : ℤ) : Set S :=
  canMeet X T m ∩ {ω | |priceGap X T m ω - X.d * a| ≤ 1}

/-- The last site with the colour of the source 0, when the sticky time r is left. -/
def touchCut (T r : ℝ) (m : ℕ) (a : ℤ) (ω : S) : ℤ :=
  Cell.IncrementSupply.cut (X.N ω) (Cell.marks (X.B ω)) (X.physical T) (X.physical r) m a

/-- The test of the S count at the site i while the sticky time left falls from r to r - κ.
For α ≥ 1/2, where the S rate is at most one, there is an S mark. For α < 1/2 the centred count
moves by more than four units in the first half of the wait. -/
def noiseFails (κ r : ℝ) (i : ℤ) : Set S :=
  if 1/2 ≤ (X.α : ℝ) then
    {ω | Cell.stream false (X.N ω) (X.B ω) i (X.physical (r - κ)) ≠
      Cell.stream false (X.N ω) (X.B ω) i (X.physical r)}
  else {ω | ∃ v : Time, r - κ/2 ≤ v ∧ (v : ℝ) ≤ r ∧
    4 < |sNoise X ω i r.toNNReal - sNoise X ω i v|}

/-- The event D_r of the book at the site k: an E launch within distance four of k in the wait, or
a failed test of the S count at k or at k + 1. -/
def waitFails (κ r : ℝ) (k : ℤ) : Set S :=
  {ω | ∃ i : ℤ, |i - k| ≤ 4 ∧
    eClocks X ω i (r - κ).toNNReal ≠ eClocks X ω i r.toNNReal} ∪
  (noiseFails X κ r k ∪ noiseFails X κ r (k + 1))

/-- The event in the integral of E:mix-n-g02-7: the wait at the change of colour fails, and both
sites there are within one unit and the difference of their continuations of the best. -/
def roughTouch (κ T r : ℝ) (m : ℕ) (a : ℤ) : Set S :=
  {ω | let k := touchCut X T r m a ω
    ω ∈ waitFails X κ r k ∧
      ω ∈ touches X T r m a (1 + |X.score 0 r 0 k ω - X.score 0 r 0 (k + 1) ω|)}

/-- Steps 2 to 4: E:mix-n-g02-5 with E:mix-n-g02-7 put in. A good change of colour pays with a
chance that depends on the wait κ alone. -/
def GoodChangeGain.{v} : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/4 → ∃ q : ℝ, 0 < q ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), X.α ≤ T → 2 * κ ≤ T →
      ∀ m : ℕ, 1 ≤ m → ∀ a : ℤ,
        ENNReal.ofReal q * X.law (meetNear X T m a) ≤ ENNReal.ofReal (callGain X T m a) +
          ENNReal.ofReal q * (2 * ∫⁻ r in Ioc (T/2) T, X.law (roughTouch X κ T r m a))

/-- The conclusion of step 5, E:mix-n-g02-8: for a short wait the failures cost little, summed
over all prices. -/
def RoughTouchSmall.{v} : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ κ < 1/4 ∧ κ < δ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), X.α ≤ T → 2 * κ ≤ T →
      ∀ m : ℕ, 1 ≤ m →
        ENNReal.ofReal X.d * ∑' a : ℤ, ∫⁻ r in Ioc (T/2) T, X.law (roughTouch X κ T r m a) ≤
          ENNReal.ofReal δ

/-- Step 5 from the time near a tie and the local tests. -/
def RoughTouchSupply.{v} : Prop :=
  UniformTouchTime.{v} → UniformRange.{v} → RoughTouchSmall.{v}

/-- The two halves give the gain for every set of prices. -/
def SetGainSplit.{v} : Prop :=
  GoodChangeGain.{v} → RoughTouchSmall.{v} → UniformSetGain.{v}

end TetrominoDeposition.Mix

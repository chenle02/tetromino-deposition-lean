/-
Le Chen. Parts of the proof. Book, Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorTarget
public import TetrominoDeposition.Sh.AnchorTestsTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell.SpatialTest (box IsLocal secant)

universe u

/-- Q0, Q1, Q3, Q5, S0 and U2, all at the original reward conventions. -/
structure TestInputs : Prop where
  layer : AnchorLayer.{u}
  growth : AnchorGrowth.{u}
  strict : AnchorStrict.{u}
  secants : AnchorSecants.{u}
  paths : AnchorPaths
  words : PathLayer.{u}

/-- Uncentred output gradient on the most recent l units ending at t. -/
def bond (n : Counts) (t l : Time) (u : ℝ) (i : ℤ) : ℝ :=
  let F := Sh.run 1 n full (t-l) (fun x => u * x) t
  F (i+1) - F i

/-- E:sh-equilibrium-6 on the common recent clocks. Either slope may
be the longer run, for use with both signs of the flat difference. -/
def AgeComparison : Prop :=
  ∀ A : ℝ, 1 < A → ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
    ∀ t l₁ l₂ : Time, let S := min l₁ l₂; let T := max l₁ l₂
      1 ≤ S → (T : ℝ) ≤ A * S → T ≤ t →
      ∀ (i : ℤ) (x y z : ℝ), -(1/2) ≤ x → x < y → y < z → z ≤ 1/2 →
      ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
        ∃ F : Set Cell.ClockField, IsLocal (box t T i (C * T)) F ∧
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts), Clocks P N →
            let g := anchorSpeed P N
            Δ ≤ min (y-x) (z-y) * (secant g y z - secant g x y) →
              (∀ᵐ ω ∂P, bond (N ω) t l₂ z i < bond (N ω) t l₁ x i →
                Cell.fieldOf (N ω) full ∈ F) ∧
              P.real {ω | Cell.fieldOf (N ω) full ∈ F} ≤
                C * (1 + (S : ℝ)) ^ C * Real.exp (-(c * S * Δ^2))

/-- Q6a. The local two-age comparison, Chapter 20. -/
def TwoAge : Prop :=
  TestInputs.{u} → AgeComparison.{u}

/-- Q6b. The spatial cover and the summed tail, Chapter 20. -/
def SpatialFromTwoAge : Prop :=
  TestInputs.{u} → AgeComparison.{u} → AnchorSpatial.{u}

/-- Q6c. Prefix control on every flat winner, Chapter 20. -/
def SegmentFromSpatial : Prop :=
  TestInputs.{u} → AnchorSpatial.{u} → AnchorSegment.{u}

/-- The common gain rate through the quadratic lower bound. -/
def RateFacts (I : ℝ → ℝ) : Prop :=
  (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ b : ℝ, 0 < b →
      (∀ m : ℕ, 1 ≤ m → 0 < gainProb P N b m) ∧
      IsGLB ((fun m : ℕ => cost P N b m) '' {m | 1 ≤ m}) (I b) ∧
      Tendsto (fun m : ℕ => cost P N b m) atTop (𝓝 (I b))) ∧
  I 0 = 0 ∧ MonotoneOn I (Ici 0) ∧ ConvexOn ℝ (Ici 0) I ∧
  ∃ c : ℝ, 0 < c ∧ ∀ b : ℝ, 0 < b → b ≤ 1 → c * b^2 ≤ I b

/-- Q6d. Concatenation and concentration, Chapter 20. -/
def RateBase : Prop :=
  TestInputs.{u} → ∃ I : ℝ → ℝ, RateFacts.{u} I

/-- Q6e. Increasing the clock rates in a sequence of boxes, Chapter 20. -/
def UpperFromSegment : Prop :=
  TestInputs.{u} → AnchorSegment.{u} →
    ∀ I : ℝ → ℝ, RateFacts.{u} I → Cell.RateUpper I

/-- Q6f. A common width and period for the return and both exclusions, Chapter 20. -/
def ReturnFromRate : Prop :=
  TestInputs.{u} → ∀ I : ℝ → ℝ, AnchorRate.{u} I → AnchorReturn.{u} I

/-- Q6g. Simultaneous prescribed connections, Chapter 20. -/
def ConnectionsFromSegment : Prop :=
  TestInputs.{u} → AnchorSegment.{u} → AnchorConnection.{u}

/-- Assemble the seven proof units to the unchanged conclusion. -/
def FromParts : Prop :=
  TwoAge.{u} → SpatialFromTwoAge.{u} → SegmentFromSpatial.{u} → RateBase.{u} →
  UpperFromSegment.{u} → ReturnFromRate.{u} → ConnectionsFromSegment.{u} →
  AnchorLayer.{u} → AnchorGrowth.{u} → AnchorStrict.{u} → AnchorSecants.{u} →
  AnchorPaths → PathLayer.{u} → AnchorTests.{u}

end TetrominoDeposition.Sh.AnchorTest

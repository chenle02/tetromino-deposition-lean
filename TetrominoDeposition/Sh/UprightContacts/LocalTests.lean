/-
Le Chen. T:sh-order, I5. Local tests at the upright reward. Book, Chapter 20. Patterned
on SQ1 Q6.
-/
module

public import TetrominoDeposition.Sh.UprightScalesTarget
public import TetrominoDeposition.Sh.UprightPathsTarget
public import TetrominoDeposition.Cell.PowerRateTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Sh.Upright

open Graphical Shells Cell.SpatialTest

universe u

namespace BarTest

/-- Free continuation through the remaining t units of physical time.
The observation site i is the starting site in increasing backward age. -/
def free (n : Counts) (t : Time) (i : ℤ) : ℝ :=
  Sh.score (3/4) n full i (Cell.initialWindow t) .output 0

def spatialFailure (n : Counts) (t : Time) (i : ℤ) (d : ℕ) (b x : ℝ) : Prop :=
  b * d + x < |free n t (i+d) - free n t i|

/-- A failure on any flat winner, ties included. The first ℓ units
read backwards use the physical window (t−ℓ,t]. -/
def segmentFailure (n : Counts) (v : ℝ) (t ℓ : Time) (i : ℤ) (δ : ℝ) : Prop :=
  ∃ p : History, Anchor.path n (Anchor.pre t) (Anchor.pre 0) p ∧ p.start = i ∧
    Upright.pay p = free n t i ∧
    let cut := Anchor.pre (t - ℓ)
    δ * ℓ < |(p.site cut : ℝ) - i| ∨
      δ * ℓ < |Upright.pay (p.restrict (Anchor.pre t) cut) - v * ℓ|

variable {Ω : Type*} [MeasurableSpace Ω]

def gainProb (P : Measure Ω) (N : Ω → Counts) (b : ℝ) (m : ℕ) : ℝ :=
  P.real {ω | (Growth.speed P N 0 + b) * m ≤ field N (m : Time) 0 0 ω}

def cost (P : Measure Ω) (N : Ω → Counts) (b : ℝ) (m : ℕ) : ℝ :=
  -(Real.log (gainProb P N b m) / m)

/-- All ordinary endpoint layers on the closed physical slab [s,s+ℓ].
At one instant a pre-to-post interval can carry a launch. -/
def inside (s ℓ : Time) (a b : Layer) : Prop :=
  Anchor.Span a b ∧ Anchor.pre (s + ℓ) ≤ a ∧ b ≤ Anchor.post s

def band (i : ℤ) (w : ℝ) : Set ℤ := {z | |(z : ℝ) - i| ≤ w}

/-- A confined return on the entire half-open slab. -/
def returns (n : Counts) (s ℓ : Time) (i : ℤ) (w threshold : ℝ) : Prop :=
  ∃ p : History, Anchor.path n (Anchor.pre (s + ℓ)) (Anchor.pre s) p ∧
    p.start = i ∧ p.finish = i ∧ p.Confined none (band i w) ∧ threshold ≤ Upright.pay p

/-- Only the start is restricted spatially. Each path gets its own subinterval. -/
def fast (n : Counts) (v : ℝ) (s ℓ : Time) (i : ℤ) (w gain : ℝ) (p : History) : Prop :=
  ∃ a b : Layer, inside s ℓ a b ∧ Anchor.path n a b p ∧ p.start ∈ band i w ∧
    v * (time b - time a) + gain ≤ Upright.pay p

def twoFast (n : Counts) (v : ℝ) (s ℓ : Time) (i : ℤ) (w gain : ℝ) : Prop :=
  ∃ p q : History, Disjoint (Anchor.used n p) (Anchor.used n q) ∧
    fast n v s ℓ i w gain p ∧ fast n v s ℓ i w gain q

/-- One event for every ordered pair and every long enough subinterval.
The endpoints are in the smaller band and the entire path in the larger one. -/
def connected (n : Counts) (v : ℝ) (s ℓ : Time) (i : ℤ) (w ε C : ℝ) : Prop :=
  ∀ x ∈ band i w, ∀ y ∈ band i w, ∀ a b : Layer, inside s ℓ a b →
    ε * ℓ ≤ time b - time a →
    ∃ p : History, Anchor.path n a b p ∧ p.start = x ∧ p.finish = y ∧
      p.Confined none (band i (C * ℓ)) ∧ v * (time b - time a) - ε * ℓ ≤ Upright.pay p

end BarTest

open BarTest

/-- Spatial tests and their summed tail, Chapter 20. D₁ precedes ω. The j-th test reads at most A
S units, truncated at time zero. -/
def BarSpatial : Prop :=
  ∃ D₁ : ℝ, 0 < D₁ ∧
    (∀ ω : ℝ, 0 < ω → ω < 1 → ∃ A C c : ℝ, 1 < A ∧ 0 < C ∧ 0 < c ∧
      ∀ (t : Time) (i : ℤ) (d : ℕ), 1 ≤ d → ∀ b x : ℝ, 0 < b → b ≤ 1 → 0 ≤ x →
        let S := scaleAt (d + x) A
        ∃ F : ℕ → Set Cell.ClockField, (∀ j, IsLocal (box t (A * S j).toNNReal i (C * S j)) (F j)) ∧
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts), Clocks P N →
            (∀ᵐ z ∂P, spatialFailure (N z) t i d b x → ∃ j, Cell.fieldOf (N z) full ∈ F j) ∧
            ∀ j, P.real {z | Cell.fieldOf (N z) full ∈ F j} ≤
              C * (1 + S j)^C * Real.exp (-(c * b^D₁ * S j * A^(-((j : ℝ) * ω))))) ∧
    ∃ D' C c : ℝ, D₁ < D' ∧ 0 < C ∧ 0 < c ∧
      ∀ (t : Time) (i : ℤ) (d : ℕ), 1 ≤ d → ∀ b x : ℝ, 0 < b → b ≤ 1 → 0 ≤ x →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          P.real {z | spatialFailure (N z) t i d b x} ≤ C * Real.exp (-(c * b^D' * (d+x)))

/-- Path tests, Chapter 20. The same D₂ serves both estimates. -/
def BarSegment : Prop :=
  ∃ D₂ : ℝ, 0 < D₂ ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ t ℓ : Time, 1 ≤ ℓ → ℓ ≤ t → ∀ (i : ℤ) (δ : ℝ), 0 < δ → δ ≤ 1 →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          P.real {z | segmentFailure (N z) (Growth.speed P N 0) t ℓ i δ} ≤
            C * Real.exp (-(c * δ^D₂ * ℓ))) ∧
    ∀ ω : ℝ, 0 < ω → ω < 1 → ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ t ℓ : Time, 1 ≤ ℓ → ℓ ≤ t → ∀ (i : ℤ) (δ : ℝ), 0 < δ → δ ≤ 1 →
        let R := fun j : ℕ => (2 : ℝ)^j * ℓ
        ∃ F : ℕ → Set Cell.ClockField, (∀ j, IsLocal (box t (C * R j).toNNReal i (C * R j)) (F j)) ∧
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts), Clocks P N →
            (∀ᵐ z ∂P, segmentFailure (N z) (Growth.speed P N 0) t ℓ i δ →
              ∃ j, Cell.fieldOf (N z) full ∈ F j) ∧
            ∀ j, P.real {z | Cell.fieldOf (N z) full ∈ F j} ≤
              C * (1 + R j)^D₂ * Real.exp (-(c * δ^D₂ * (R j)^(1 - ω/4)))

/-- Bar gain rate, Chapter 20. A single I on all clock spaces. The choice of gain uses
Cell.ChoiceFromBounds on the displayed powers. -/
def BarRate (I : ℝ → ℝ) : Prop :=
  (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ b : ℝ, 0 < b →
      (∀ m : ℕ, 1 ≤ m → 0 < gainProb P N b m) ∧
      IsGLB ((fun m : ℕ => BarTest.cost P N b m) '' {m | 1 ≤ m}) (I b) ∧
      Tendsto (fun m : ℕ => BarTest.cost P N b m) atTop (𝓝 (I b))) ∧
  I 0 = 0 ∧ MonotoneOn I (Ici 0) ∧ ConvexOn ℝ (Ici 0) I ∧
  (∃ σ c C : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < c ∧ 0 < C ∧ Cell.Rate.PowerBounds I σ c C) ∧
  Cell.Rate.Doubling I

/-- Fast return and both separate exclusions, Chapter 20. The positive event only reads the
replacement band. -/
def BarReturn (I : ℝ → ℝ) : Prop :=
  ∃ D₃ C : ℝ, 0 < D₃ ∧ 1 ≤ C ∧
    ∀ b : ℝ, 0 < b → b ≤ 1/2 → I (2*b) ≤ 8 * I b →
    ∃ w l₀ : ℕ, 1 ≤ w ∧ 1 ≤ l₀ ∧ (w : ℝ) ≤ C * b^(-D₃) ∧ (l₀ : ℝ) ≤ C * b^(-D₃) ∧
    ∀ m : ℕ, C * b^(-D₃) ≤ ((m * l₀ : ℕ) : ℝ) → ∀ (s : Time) (i : ℤ),
      let ℓ : Time := ((m * l₀ : ℕ) : Time)
      ∃ F : Set Cell.ClockField, IsLocal (box (s + ℓ) ℓ i w) F ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          let v := Growth.speed P N 0
          Real.exp (-(1.1 * (ℓ : ℝ) * I b)) ≤ P.real {z | Cell.fieldOf (N z) full ∈ F} ∧
          (∀ᵐ z ∂P, Cell.fieldOf (N z) full ∈ F → returns (N z) s ℓ i w ((v+b) * ℓ)) ∧
          P.real {z | twoFast (N z) v s ℓ i w (0.995 * b * ℓ)} ≤
            Real.exp (-(1.75 * (ℓ : ℝ) * I b)) ∧
          P.real {z | ∃ p, fast (N z) v s ℓ i w (3 * b * ℓ) p} ≤
            Real.exp (-(1.75 * (ℓ : ℝ) * I b))

/-- Prescribed connections, Chapter 20. The exceptional test reads only this slab, with radius C
ℓ. -/
def BarConnection : Prop :=
  ∃ D₄ C c : ℝ, 0 < D₄ ∧ 1 ≤ C ∧ 0 < c ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ ℓ : Time, C * ε^(-D₄) ≤ (ℓ : ℝ) →
    ∀ w : ℝ, 0 ≤ w → w ≤ c * ε^2 * ℓ → ∀ (s : Time) (i : ℤ),
    ∃ F : Set Cell.ClockField, IsLocal (box (s + ℓ) ℓ i (C * ℓ)) F ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        P.real {z | Cell.fieldOf (N z) full ∈ F} ≤ C * Real.exp (-(c * ε^D₄ * ℓ)) ∧
        ∀ᵐ z ∂P, Cell.fieldOf (N z) full ∉ F → connected (N z) (Growth.speed P N 0) s ℓ i w ε C

/-- Local estimates for the bar at a common excess rate. -/
def BarTests : Prop :=
  BarSpatial.{u} ∧ BarSegment.{u} ∧
    (∃ I : ℝ → ℝ, BarRate.{u} I ∧ BarReturn.{u} I) ∧ BarConnection.{u}

/-- The local tests of I5 under precisely the inputs. -/
def BarTestsFromScales : Prop :=
  UprightGrowth.{u} → UprightStationary.{u} → UprightMeanPower.{u} → Tilts.NearZero.{u} →
    UprightEnvelope.{u} → UprightSecants.{u} → BarTests.{u}

end TetrominoDeposition.Sh.Upright

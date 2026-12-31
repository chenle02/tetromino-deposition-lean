/-
Le Chen. T:sh-order, I10b. The strict bar ratios, E:sh-bar-count-R. Book, Chapter 20,
taking the quantifiers of P:tt-ratios in Chapter 16. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightConnectionsTarget
public import TetrominoDeposition.Cell.CommonOrderTarget
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright

open Graphical Shells.Variables

universe u

/-- F_t(h,i) with the starting affine value already subtracted. -/
def field {Ω : Type*} (N : Ω → Counts) (t : Time) (h : ℝ) (i : ℤ) (ω : Ω) : ℝ :=
  score (3/4) (N ω) full i (Cell.initialWindow t) .output h

/-- The actual integer height at column zero, viewed as a real number. -/
def height {Ω : Type*} (N : Ω → Counts) (t : Time) (ω : Ω) : ℝ :=
  ((flow raise (N ω) (fun _ => (1,true)) 0 0 t 0 : ℕ) : ℝ)

/-- I1. One velocity for every clock space, with the tilted mean at
each fixed duration and its asymptotic slope. -/
def Speed (g : ℝ → ℝ) : Prop :=
  (∀ h, g (-h) = g h) ∧ ConvexOn ℝ univ g ∧ 0 ≤ g 0 ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    (∀ h, Cell.velocity P N (fun _ _ => (1,true)) (4*h) / 4 = g h) ∧
    ∀ h : ℝ,
      (∀ t i, Integrable (field N t h i) P) ∧
      (∀ t, (∫ ω, field N t h 0 ω ∂P) ≤ (t : ℝ) * g h) ∧
      Tendsto (fun t : Time => (∫ ω, field N t h 0 ω ∂P) / (t : ℝ)) atTop (𝓝 (g h))

/-- I8d. Only the flat spatial increments are used here. -/
def FlatMoments : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 0 < t → ∀ j : ℕ, 1 ≤ j →
      let X := fun ω => field N t 0 j ω - field N t 0 0 ω
      MemLp X (ENNReal.ofReal p) P ∧ lpNorm X (ENNReal.ofReal p) P ≤ C * √(j : ℝ)

/-- I9a. A single upper-tail test uses a common output time T and
all shorter durations. The opposite tail is only at a fixed duration. -/
def FixedTails (v : ℝ) (B : ℝ → ℝ) : Prop :=
  ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ t₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      ∀ T : Time, t₀ ≤ (T : ℝ) → ∀ z : ℝ, 1 ≤ z →
        (∀ J : Set ℤ, (∀ i ∈ J, ∀ j ∈ J, |(i : ℝ) - j| ≤ 2 * (B T)^2) →
          P.real {ω | ∃ s : Time, s ≤ T ∧ ∃ y ∈ J, ∃ (x : ℤ) (q : ℝ),
            best (3/4) (N ω) full s T x y = ↑q ∧
            z * B T < q - ((T : ℝ) - s) * v + |(x : ℝ) - y| / (2 * B T)} ≤
              C * Real.exp (-(c*z))) ∧
        ∀ r : Time, r ≤ T →
          P.real {ω | z * B T < (r : ℝ) * v - field N r 0 0 ω} ≤ C * Real.exp (-(c*z))

/-- I9c. A preliminary lower power, mean absolute deviation and
standard deviation in book units. No strict upper power is assumed. -/
def Preliminary (B : ℝ → ℝ) : Prop :=
  ∃ a₀ c C t₀ : ℝ, 0 < a₀ ∧ 0 < c ∧ 0 < C ∧ 1 ≤ t₀ ∧
    (∀ s t : ℝ, t₀ ≤ s → s ≤ t → c * (t/s)^a₀ ≤ B t / B s) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, t₀ ≤ (t : ℝ) →
      let F := field N t 0 0
      let L := ∫ ω, |F ω - ∫ w, F w ∂P| ∂P
      MemLp F 2 P ∧ c * B t ≤ L ∧ L ≤ C * B t ∧
        c * B t ≤ √(variance F P) ∧ √(variance F P) ≤ C * B t

/-- The gain comparison has the exponent and the constant obtained
from the very same scale ratio. -/
def SmallSlopes (S : Scales) (g : ℝ → ℝ) : Prop :=
  ∀ h H : ℝ, 0 < h → h ≤ H → H ≤ 1 / S.B S.t₀ →
    0 < kappa g h ∧ 0 < kappa g H ∧
    kappa g h / kappa g H ≤ S.R^(1/S.b) * (h/H)^(1/S.b - 1)

def varianceBand (S : Scales) (c C s t X Y : ℝ) : Prop :=
  0 < X ∧ 0 < Y ∧ c * (t/s)^(2*S.a) ≤ Y/X ∧ Y/X ≤ C * (t/s)^(2*S.b)

/-- The two ratios use true variances at both ages, with the physical
factor of sixteen explicit and all constants uniform in the clocks. -/
def VarianceRatios (S : Scales) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      let F := fun t => field N t 0 0
      let H := height N
      (∀ t : Time, S.t₀ ≤ (t : ℝ) →
        MemLp (F t) 2 P ∧ MemLp (H t) 2 P ∧ variance (H t) P = 16 * variance (F t) P) ∧
      ∀ s t : Time, S.t₀ ≤ (s : ℝ) → s ≤ t →
        varianceBand S c C s t (variance (F s) P) (variance (F t) P) ∧
        varianceBand S c C s t (variance (H s) P) (variance (H t) P)

end TetrominoDeposition.Sh.Upright

namespace TetrominoDeposition.Sh

open Shells.Variables

/-- The caller may absorb earlier large-time thresholds. B is unchanged
at every real argument, including below the new cutoff. -/
def UprightRatios.{u} : Prop :=
  UprightPaths.{u} → ∀ g B : ℝ → ℝ, Upright.Speed.{u} g → Upright.FlatMoments.{u} →
    Cell.PhysicalScaleProps g B → Upright.FixedTails.{u} (g 0) B → Upright.Preliminary.{u} B →
    Cell.StrictDrop B ∧ ∀ T : ℝ, ∃ S : Scales,
      S.B = B ∧ T ≤ S.t₀ ∧ S.Physical g ∧ S.a ≤ 1/4 ∧
      Upright.SmallSlopes S g ∧ Upright.VarianceRatios.{u} S

end TetrominoDeposition.Sh

/-
Le Chen. T:exit-up, seven statements and the implication assembling them. Book, Chapter 12.
Parent target.
-/
module

public import TetrominoDeposition.Later.ExitUp.Target
public import TetrominoDeposition.Mix.BandMoment

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Later.Crossover.Parts

open Graphical (Counts Time)

universe u

def exitSlope : ℝ := Real.sqrt 3 / (4 * Real.pi)

def exitWindow : Time := 1 / 400

/-- Physical variance on the sticky clock. Used only for positive α. -/
def scaledCurve (α : unitInterval) (V : Time → ℝ) (s : Time) : ℝ :=
  (α : ℝ) * V (s / unitInterval.toNNReal α)

def flatVariance {Ω : Type*} [MeasurableSpace Ω] (r : ℝ) (P : Measure Ω)
    (N : Ω → Counts) (W : Ω → Mix.Noise) (s : Time) : ℝ :=
  variance (Mix.flat r N W 0 s) P

def varianceEnvelopes (F : Time → ℝ) : Prop :=
  ∀ s : Time, 1 - Real.exp (-(s : ℝ)) ≤ F s ∧ F s ≤ (Real.exp (2 * (s : ℝ)) - 1) / 2

/-- One choice of law per curve, valid at all durations. Keep the rate-one
Brownian clocks for the error calculation at fraction zero. -/
def ClockData (V : unitInterval → Time → ℝ) (U : Time → ℝ) : Prop :=
  (∀ α : unitInterval, 0 < (α : ℝ) →
    let r := Real.sqrt (α : ℝ)
    varianceEnvelopes (scaledCurve α (V α)) ∧
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (N : Ω → Counts) (W : Ω → Mix.Noise),
        Mix.CentredNoise (1 - r ^ 2) P N W ∧ scaledCurve α (V α) = flatVariance r P N W) ∧
  varianceEnvelopes U ∧
  (∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
    ∃ (N : Ω → Counts) (W : Ω → Mix.Noise),
      Mix.BrownianClocks P N W ∧ U = flatVariance 0 P N W) ∧
  ∀ s, Tendsto (fun α : unitInterval => scaledCurve α (V α) s) (𝓝[>] 0) (𝓝 (U s))

/-- X2a. Change of clock, the two bounds and pointwise convergence. -/
def ClockTransfer : Prop :=
  ∀ (V : unitInterval → Time → ℝ) (U : Time → ℝ),
    (∀ α : unitInterval, 0 < (α : ℝ) → IsPhysicalVariance.{u} α (V α)) →
    IsBrownianVariance.{u} U → ClockData.{u} V U

/-- One constant per compact interval works for all rewards and all models. -/
def UniformMoments : Prop :=
  ∀ T : Time, ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (W : Ω → Mix.Noise), Mix.CentredNoise (1 - r ^ 2) P N W →
      ∀ s t : Time, s ≤ t → t ≤ T →
        let X := Mix.flat r N W 0
        let bound := C * ((t : ℝ) - s)
        |(∫ ω, X t ω ∂P) - (∫ ω, X s ω ∂P)| ≤ bound ∧
        |(∫ ω, (X t ω) ^ 2 ∂P) - (∫ ω, (X s ω) ^ 2 ∂P)| ≤ bound ∧
        |flatVariance r P N W t - flatVariance r P N W s| ≤ bound

/-- E:brownian-ratio-drift in the original heights, before dividing by √s.
The term one is the variance rate of the Brownian motion at zero. -/
def brownianRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Counts) (W : Ω → Mix.Noise) (s : Time) : ℝ :=
  let X := fun i => Mix.flat 0 N W i s
  let M := fun ω => max (X 0 ω) (max (X (-1) ω) (X 1 ω))
  1 + (∫ ω, (M ω) ^ 2 - (X 0 ω) ^ 2 ∂P) -
    2 * (∫ ω, X 0 ω ∂P) * (∫ ω, M ω - X 0 ω ∂P)

/-- The right increment has a remainder uniform in the starting time,
including zero. The admissible step size may depend on the law. -/
def VarianceExpansion (F D : Time → ℝ) : Prop :=
  F 0 = 0 ∧ ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ s d : Time, 0 < d → (d : ℝ) ≤ δ → s + d ≤ exitWindow →
      |F (s + d) - F s - (d : ℝ) * D s| ≤ η * d

/-- X2b. The compact estimates for all rewards and the first-order
increment of the Brownian variance at reward zero. -/
def LocalIncrements : Prop :=
  UniformMoments.{u} ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (W : Ω → Mix.Noise), Mix.BrownianClocks P N W →
      VarianceExpansion (flatVariance 0 P N W) (brownianRate P N W)

/-- Near zero use the extended ratio. In the crossing tests the argument
of V is physical time, even when the compact interval is in sticky time. -/
def RatioControl (V : unitInterval → Time → ℝ) (U : Time → ℝ) : Prop :=
  Continuous (varianceRatio U) ∧
  (∀ α : unitInterval, 0 < (α : ℝ) → Continuous (varianceRatio (V α))) ∧
  (∀ T : Time, TendstoUniformlyOn
    (fun (α : unitInterval) s => varianceRatio (V α) (s / unitInterval.toNNReal α))
    (varianceRatio U) (𝓝[>] 0) (Icc 0 T)) ∧
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ z : ℝ, 0 < z ∧ (1 - Real.exp (-z)) / z = 1 - ε ∧
      (∀ y : ℝ, 0 < y → (1 - Real.exp (-y)) / y = 1 - ε → y = z) ∧
      ∀ α : unitInterval, 0 < (α : ℝ) →
        ENNReal.ofReal z ≤ ENNReal.ofReal (α : ℝ) * lowerExit (V α) ε

/-- X2c. Compact convergence through zero and the lower barrier. -/
def RatiosFromMoments : Prop :=
  UniformMoments.{u} → ∀ (V : unitInterval → Time → ℝ) (U : Time → ℝ),
    ClockData.{u} V U → RatioControl V U

/-- X2d. The three coordinates have the product of standard normal laws. -/
def GaussianMaximum : Prop :=
  let γ := gaussianReal 0 1
  let law := γ.prod (γ.prod γ)
  let M := fun p : ℝ × ℝ × ℝ => max p.1 (max p.2.1 p.2.2)
  Integrable (fun p => (M p) ^ 2) law ∧
    (∫ p, (M p) ^ 2 ∂law) - 1 = Real.sqrt 3 / (2 * Real.pi)

def InitialRate (D : Time → ℝ) : Prop :=
  ∀ s ∈ Icc 0 exitWindow,
    |D s - 1 - 2 * exitSlope * s| ≤ 32 * (s : ℝ) ^ 2

/-- X2e. Control the rate on the two events separated by the first
update at one of the three sites. -/
def ErrorFromGaussian : Prop :=
  GaussianMaximum →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (W : Ω → Mix.Noise), Mix.BrownianClocks P N W →
      InitialRate (brownianRate P N W)

def InitialShape (U : Time → ℝ) : Prop :=
  StrictMonoOn (varianceRatio U) (Ioc 0 exitWindow) ∧
  ∀ s ∈ Ioc 0 exitWindow,
    |varianceRatio U s - 1 - exitSlope * s| ≤ (32 / 3 : ℝ) * (s : ℝ) ^ 2

/-- X2f. Deterministic comparison on the initial interval. -/
def CurvatureFromSteps : Prop :=
  ∀ F D : Time → ℝ, VarianceExpansion F D → InitialRate D → InitialShape F

/-- X2g. Inversion, exact first attainment and the two one-sided limits.
The liminf uses every tolerance in the open unit interval. -/
def ExitsFromRatios : Prop :=
  ∀ (V : unitInterval → Time → ℝ) (U : Time → ℝ), RatioControl V U → InitialShape U →
    let R₀ := varianceRatio U
    (∃ r : ℝ → Time,
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4000 →
        r ε ∈ Ioo 0 exitWindow ∧ R₀ (r ε) = 1 + ε ∧
        (∀ s ∈ Ioo 0 exitWindow, R₀ s = 1 + ε → s = r ε) ∧
        (∀ᶠ α in 𝓝[>] (0 : unitInterval), ∃ t : Time, 0 < t ∧
          bandExit (V α) ε = (t : ℝ≥0∞) ∧ V α t / t = 1 + ε) ∧
        Tendsto (fun α : unitInterval => ENNReal.ofReal (α : ℝ) * bandExit (V α) ε)
          (𝓝[>] 0) (𝓝 (r ε : ℝ≥0∞))) ∧
      Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun ε => (r ε : ℝ) - ε / exitSlope)
        (fun ε => ε ^ 2)) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ z : ℝ, 0 < z ∧ (1 - Real.exp (-z)) / z = 1 - ε ∧
        (∀ y : ℝ, 0 < y → (1 - Real.exp (-y)) / y = 1 - ε → y = z) ∧
        ENNReal.ofReal (max (exitWindow : ℝ) z) ≤
          liminf (fun α : unitInterval => ENNReal.ofReal (α : ℝ) * lowerExit (V α) ε)
            (𝓝[>] 0)

/-- Assembly statement. All seven pieces use the same universe for their
probability spaces. No external premise is added to ExitUp. -/
def FromParts : Prop :=
  ClockTransfer.{u} → LocalIncrements.{u} → RatiosFromMoments.{u} →
    GaussianMaximum → ErrorFromGaussian.{u} → CurvatureFromSteps →
    ExitsFromRatios → ExitUp.{u}

end TetrominoDeposition.Later.Crossover.Parts

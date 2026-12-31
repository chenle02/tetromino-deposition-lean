/- Le Chen. I2, L:sh-i2. Adapted from Sh/AnchorRaysTarget for move reward 3/4. -/
module

public import TetrominoDeposition.Sh.UprightEquilibrium.Types
public import TetrominoDeposition.Mix.ZeroRaysTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Equilibrium

open Graphical Cell

universe u

namespace Rays

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts)

/-- E|Z_s^0(0)| at the slope b: the mean distance of the score from s g(b). -/
def scoreMean (b s : ℝ) : ℝ :=
  ∫ ω, |field N s.toNNReal b 0 ω - s * Growth.speed P N b| ∂P

/-- D(T) at the slope b, with exponent 3/4. -/
def scale (b T : ℝ) : ℝ := Speed.horizonScale (scoreMean P N b) T

/-- The two tails. All suffixes end at the same time s ≤ T. The first event asks for one path with
output y in an interval of length D(T), from any cut a and any site x. -/
def Tails (b ν h : ℝ) : Prop :=
  ∃ C c T₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ s : Time, (s : ℝ) ≤ T →
    let D := scale P N b T
    let g := Growth.speed P N
    (∀ m z : ℝ, 1 ≤ z →
      P.real {ω | ∃ (a : Time) (y : ℤ), a ≤ s ∧ m ≤ y ∧ (y : ℝ) ≤ m + D ∧
        ∃ cs x v, moves (3/4) (N ω) full a y (Ioc a s) cs x v ∧
          z * D < v + b * ((x : ℝ) - y) - ((s : ℝ) - a) * g b +
            h / 2 * |(x : ℝ) - y - ν * ((s : ℝ) - a)|} ≤ C * Real.exp (-(c * z))) ∧
    ∀ z : ℝ, 1 ≤ z →
      P.real {ω | field N s b 0 ω - s * g b < -(z * D)} ≤ C * Real.exp (-(c * z))

/-- One winning path at the slope b to the output 0 at age T has centred score at least -R, and
at every cut s its site is within R of ν (T - s). At a ring at the cut the site is the later one. -/
def InStrip (b ν T R : ℝ) (ω : Ω) : Prop :=
  ∃ cs x v, moves (3/4) (N ω) full 0 0 (Ioc 0 T.toNNReal) cs x v ∧
    v + b * x = field N T.toNNReal b 0 ω ∧
    -R ≤ v + b * x - T * Growth.speed P N b ∧
    ∀ s : Time, (s : ℝ) ≤ T → ∀ (z : ℤ) (later earlier : List ℤ) (a d : ℝ),
      moves (3/4) (N ω) full s 0 (Ioc s T.toNNReal) later z d →
      moves (3/4) (N ω) full 0 z (Ioc 0 s) earlier x a →
      cs = later ++ earlier → |(z : ℝ) - ν * (T - s)| ≤ R

/-- The rest of the first half. The first four clauses are the hypotheses of `Speed.AffineTimes`,
which gives D(T) → ∞ and the times of equality. -/
def Paths (b ν h : ℝ) : Prop :=
  let m := scoreMean P N b
  (∀ s, 0 ≤ s → 0 ≤ m s) ∧ ContinuousOn m (Ici 0) ∧ ¬ BddAbove (m '' Ici 0) ∧
  Tendsto (fun s => m s / s ^ ((3 : ℝ) / 4)) atTop (𝓝 0) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ θ : ℝ, θ = 0 ∨ θ = h / 4 ∨ θ = -(h / 4) →
    ∃ E : Set Ω, MeasurableSet E ∧ 1 / 2 ≤ P.real E ∧
      ∀ᵐ ω ∂P, ω ∈ E → InStrip P N (b + θ) ν T (C * scale P N b T) ω

end Rays

open Rays

/-- **The interface.** On every realization of the clocks and every affine piece of the speed,
both tails and the paths in the strip. A piece is that of `Mix.ZeroRays`. -/
def BarRayInterface : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → ∀ l r b ν h : ℝ, Mix.ZeroRays.Piece (Growth.speed P N) l r b ν h →
      Tails P N b ν h ∧ Paths P N b ν h

/-- **D1.** The two tails, from E1. -/
def BarRayTails : Prop :=
  Data.{u} →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → ∀ l r b ν h : ℝ, Mix.ZeroRays.Piece (Growth.speed P N) l r b ν h →
      Tails P N b ν h

/-- **D2.** The paths in the strip, from E1 and the tails. -/
def BarRayPaths : Prop :=
  Data.{u} →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → ∀ l r b ν h : ℝ, Mix.ZeroRays.Piece (Growth.speed P N) l r b ν h →
      Tails P N b ν h → Paths P N b ν h

/-- **D3.** From E1 and the interface, every affine interval of the speed lies in an affine ray. -/
def BarRayExclusion : Prop :=
  Data.{u} → BarRayInterface.{u} →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → Speed.AffineRays (Growth.speed P N)

end TetrominoDeposition.Sh.Upright.Equilibrium

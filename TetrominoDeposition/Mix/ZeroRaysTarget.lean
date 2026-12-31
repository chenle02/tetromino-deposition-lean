/-
Le Chen. The affine rays of the speed at the Brownian endpoint α = 0: tails, paths and the
exclusion, with one interface. Statements only. Book, Chapter 14: L:power-affine-paths,
L:power-affine-ends, L:power-affine-cost and the first sentence of P:power-strict, all at α =
0. At positive fractions these are the units of Speed/RaysAssembly.
-/
module

public import TetrominoDeposition.Mix.OrderTarget
public import TetrominoDeposition.Mix.NoiseTarget
public import TetrominoDeposition.Speed.AffineTimesTarget
public import TetrominoDeposition.Speed.StrictNearZeroTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)

universe u

namespace ZeroRays

/-- The function g is affine with slope ν on [l,r], and [b-h,b+h] lies in [l,r]. Nothing is
assumed about the two ends. -/
structure Piece (g : ℝ → ℝ) (l r b ν h : ℝ) : Prop where
  pos : 0 < h
  small : h ≤ 1
  left : l ≤ b - h
  right : b + h ≤ r
  line : ∀ e ∈ Icc l r, g e = g b + ν * (e - b)

/-- G_{t-a}(v,y) at α = 0, over the window (a,t]. The paths run backwards from the output y at
age t to the cut a. A path with site x at the cut and noise q has the reward q + v (x - y). -/
def straight (n : Counts) (w : Noise) (v : ℝ) (y : ℤ) (a t : Time) : ℝ :=
  sSup ((fun p : List ℤ × ℤ × ℝ => p.2.2 + v * ((p.2.1 : ℝ) - y)) '' noiseRoutes 0 n w a t y)

variable {S : Type*} [MeasurableSpace S] (g : ℝ → ℝ) (P : Measure S) (N : S → Counts)
  (W : S → Noise)

/-- E|Z_s^0(0)| of E:power-affine-score at the slope b. -/
def scoreMean (b s : ℝ) : ℝ :=
  ∫ ω, |straight (N ω) (W ω) b 0 0 s.toNNReal - s * g b| ∂P

/-- D(T) of E:power-affine-size at the slope b, with β = 3/4. -/
def scale (b T : ℝ) : ℝ := Speed.horizonScale (scoreMean g P N W b) T

/-- E:power-affine-tails. All suffixes end at the same time s ≤ T. The first event asks for one
path from an output in an interval of length D(T) to any cut and any site. -/
def Tails (b ν h : ℝ) : Prop :=
  ∃ C c T₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ s : Time, (s : ℝ) ≤ T →
    let D := scale g P N W b T
    (∀ m z : ℝ, 1 ≤ z →
      P.real {ω | ∃ (a : Time) (y : ℤ), a ≤ s ∧ m ≤ y ∧ (y : ℝ) ≤ m + D ∧
        ∃ p ∈ noiseRoutes 0 (N ω) (W ω) a s y,
          z * D < p.2.2 + b * ((p.2.1 : ℝ) - y) - ((s : ℝ) - a) * g b +
            h / 2 * |(p.2.1 : ℝ) - y - ν * ((s : ℝ) - a)|} ≤ C * Real.exp (-(c * z))) ∧
    ∀ z : ℝ, 1 ≤ z →
      P.real {ω | straight (N ω) (W ω) b 0 0 s - s * g b < -(z * D)} ≤ C * Real.exp (-(c * z))

/-- One maximizing path at the slope v to the output 0 at age T has centred reward at least
-R, and at every cut s its site is within R of ν (T - s). At a ring at the cut the site is the
later one. The earlier one is the limit of the sites at the cuts just below. -/
def InStrip (v ν T R : ℝ) (ω : S) : Prop :=
  ∃ p ∈ noiseRoutes 0 (N ω) (W ω) 0 T.toNNReal 0,
    p.2.2 + v * (p.2.1 : ℝ) = straight (N ω) (W ω) v 0 0 T.toNNReal ∧
    -R ≤ p.2.2 + v * (p.2.1 : ℝ) - T * g v ∧
    ∀ s : Time, (s : ℝ) ≤ T →
      ∀ later ∈ noiseRoutes 0 (N ω) (W ω) s T.toNNReal 0,
      ∀ earlier ∈ noiseRoutes 0 (N ω) (W ω) 0 s later.2.1,
        p.1 = later.1 ++ earlier.1 → |(later.2.1 : ℝ) - ν * (T - s)| ≤ R

/-- The rest of L:power-affine-paths. The first four clauses are the hypotheses of
`Speed.AffineTimes`, which then gives D(T) → ∞ and the times E:power-affine-times. -/
def Paths (b ν h : ℝ) : Prop :=
  let m := scoreMean g P N W b
  (∀ s, 0 ≤ s → 0 ≤ m s) ∧ ContinuousOn m (Ici 0) ∧ ¬ BddAbove (m '' Ici 0) ∧
  Tendsto (fun s => m s / s ^ ((3 : ℝ) / 4)) atTop (𝓝 0) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ θ : ℝ, θ = 0 ∨ θ = h / 4 ∨ θ = -(h / 4) →
    ∃ E : Set S, MeasurableSet E ∧ 1 / 2 ≤ P.real E ∧
      ∀ᵐ ω ∂P, ω ∈ E → InStrip g N W (b + θ) ν T (C * scale g P N W b T) ω

end ZeroRays

open ZeroRays

/-- **The interface.** L:power-affine-paths at α = 0 for the function g: on every realization of
the Brownian model and every affine piece of g, both tails and the paths in the strip. -/
def ZeroInterface (g : ℝ → ℝ) : Prop :=
  ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → Counts) (W : S → Noise), BrownianClocks P N W →
    ∀ l r b ν h : ℝ, Piece g l r b ν h → Tails g P N W b ν h ∧ Paths g P N W b ν h

/-- **Part (a), first half.** E:power-affine-tails for the speed at α = 0. -/
def ZeroTails : Prop :=
  ∀ g : ℝ → ℝ, ScoreSpeed.{u} 0 g →
  ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → Counts) (W : S → Noise), BrownianClocks P N W →
    ∀ l r b ν h : ℝ, Piece g l r b ν h → Tails g P N W b ν h

/-- **Part (a), second half.** From the tails, the rest of L:power-affine-paths at α = 0. -/
def ZeroPaths : Prop :=
  ∀ g : ℝ → ℝ, ScoreSpeed.{u} 0 g →
  ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → Counts) (W : S → Noise), BrownianClocks P N W →
    ∀ l r b ν h : ℝ, Piece g l r b ν h → Tails g P N W b ν h → Paths g P N W b ν h

/-- **Part (b).** Stationary laws at the two ends, the cost of a displacement and the count of
lists: from the interface, every affine interval of the speed at α = 0 lies in an affine ray. -/
def ZeroExclusion : Prop :=
  ∀ g : ℝ → ℝ, ScoreSpeed.{u} 0 g → ZeroInterface.{u} g → Speed.AffineRays g

end TetrominoDeposition.Mix

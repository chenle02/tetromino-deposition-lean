/-
Le Chen. The two constants of T:goe-flat, statement only: the variance per step D of the
stationary profile and the response Λ to a slope, with the speed and the scale that go with
them. Book, Chapters 1 and 18 (part 2 of L:goe-lattice).
-/
module

public import TetrominoDeposition.Mix.OrderTarget
public import TetrominoDeposition.Cell.TwoProfilesTarget
public import TetrominoDeposition.Cell.PhysicalScaleTarget
public import TetrominoDeposition.Cell.FixedTailsTarget
public import TetrominoDeposition.Cell.GaussianTarget
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Goe

open Graphical Cell

universe u

/-! ### The variance per step -/

/-- σ is the law of the profile P of the book, pinned at zero. On every marked clock space
the height differences at time r from the flat start converge in law to those of σ, jointly
at any finite set of sites, as r → ∞ through the reals. -/
def FlatProfile (α : unitInterval) (σ : Gaussian.Law) [IsProbabilityMeasure σ] : Prop :=
  (∀ᵐ Y ∂σ, Y 0 = 0) ∧
  ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
    ∀ H, FlatSolution P N B H → ∀ J : Finset ℤ,
      TendstoInDistribution (fun (r : ℝ≥0) ω (i : J) => (H ω i r : ℝ) - (H ω 0 r : ℝ)) atTop
        (fun (Y : Profile ℝ) (i : J) => Y i) (fun _ => P) σ

/-- D is the limit of E P(l)² / l for a profile P of law σ. The second moments are finite. -/
def StepVarianceOf (σ : Gaussian.Law) (D : ℝ≥0) : Prop :=
  (∀ l : ℕ, Integrable (fun Y : Profile ℝ => Y l ^ 2) σ) ∧
  Tendsto (fun l : ℕ => (∫ Y : Profile ℝ, Y l ^ 2 ∂σ) / (l : ℝ)) atTop (𝓝 (D : ℝ))

/-- D is the variance per step of the profile of the flat start at fraction α. -/
def StepVarianceAt (α : unitInterval) (D : ℝ≥0) : Prop :=
  ∃ (σ : Gaussian.Law) (_ : IsProbabilityMeasure σ), FlatProfile.{u} α σ ∧ StepVarianceOf σ D

/-! ### The response to a slope -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mean height at zero at time m from the start i ↦ Y i + z i, over the clocks and
the marks and over an independent profile Y of law ν. There is no floor. -/
def tiltedMean (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (ν : Gaussian.Law)
    (m : ℕ) (z : ℝ) : ℝ :=
  ∫ w, Endgame.height (N w.1) (B w.1) (m : ℝ≥0) 0 (fun i => w.2 i + z * (i : ℝ)) ∂P.prod ν

/-- 𝓡(m), the second derivative of the tilted mean at slope zero. -/
def slopeResponse (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (ν : Gaussian.Law)
    (m : ℕ) : ℝ :=
  deriv (deriv (tiltedMean P N B ν m)) 0

/-- Λ is the limit of 2^(-j) 𝓡(2^j), for the two-sided walk with N(0,D) steps, on every
marked clock space. At large m the means are those of integrable variables, and both
derivatives in 𝓡(m) exist. -/
def ResponseAt (α : unitInterval) (D : ℝ≥0) (Λ : ℝ) : Prop :=
  ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
    ∀ (ν : Gaussian.Law) [IsProbabilityMeasure ν], Gaussian.Walk ν D →
      (∀ᶠ m : ℕ in atTop,
        (∀ᶠ z : ℝ in 𝓝 0,
          Integrable (fun w : S × Profile ℝ => Endgame.height (N w.1) (B w.1) (m : ℝ≥0) 0
            (fun i => w.2 i + z * (i : ℝ))) (P.prod ν) ∧
          DifferentiableAt ℝ (tiltedMean P N B ν m) z) ∧
        DifferentiableAt ℝ (deriv (tiltedMean P N B ν m)) 0) ∧
      Tendsto (fun j : ℕ => slopeResponse P N B ν (2 ^ j) / (2 : ℝ) ^ j) atTop (𝓝 Λ)

/-! ### The lines of the book -/

/-- The steps of P have mean zero. -/
def ZeroMeanSteps (σ : Gaussian.Law) : Prop :=
  ∀ i : ℤ, Integrable (fun Y : Profile ℝ => Y (i + 1) - Y i) σ ∧
    ∫ Y : Profile ℝ, (Y (i + 1) - Y i) ∂σ = 0

/-- The joint law of the differences is stationary under the growth rule: evolve P for a
time t on independent clocks and marks and pin the result at zero. Its law is that of P. -/
def GrowthStationary (α : unitInterval) (σ : Gaussian.Law) : Prop :=
  ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B → ∀ t : ℝ≥0,
    HasLaw (fun p : S × Profile ℝ =>
      Ages.repin (fun i => Endgame.height (N p.1) (B p.1) t i p.2)) σ (P.prod σ)

/-- The clauses of the book for one choice of the speed v, the scale B, the law σ of P, and the
constants D and Λ: Chapter 1, then Chapter 18 without the display for φ. -/
def BookClauses (α : unitInterval) (v B : ℝ → ℝ) (σ : Gaussian.Law) [IsProbabilityMeasure σ]
    (D : ℝ≥0) (Λ : ℝ) : Prop :=
  -- the profile
  FlatProfile.{u} α σ ∧ ZeroMeanSteps σ ∧ GrowthStationary.{u} α σ ∧
  -- the two constants
  StepVarianceOf σ D ∧ 0 < D ∧ ResponseAt.{u} α D Λ ∧ 0 < Λ ∧
  -- the speed, and the scale with t κ(1/B(t)) = B(t)
  Mix.PhysicalSpeed.{u} α v ∧
  (∀ t : ℝ, 0 < t → 0 < B t ∧ t * (v (1 / B t) - v 0) = B t) ∧
  (∃ c C t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t → c * t ≤ B t ^ 3 ∧ B t ^ 3 ≤ C * t) ∧
  ∃ c C p₀ : ℝ, 0 < c ∧ 0 < p₀ ∧ ∀ p : ℝ, |p| ≤ p₀ →
    c * p ^ 2 ≤ v p - v 0 ∧ v p - v 0 ≤ C * p ^ 2

/-- **The constants, as in the book.** At every positive fraction the clocks exist, and the
clauses of the book hold for some v, B, σ, D and Λ. -/
def BookConstantsTarget : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∃ (v B : ℝ → ℝ) (σ : Gaussian.Law) (_ : IsProbabilityMeasure σ) (D : ℝ≥0) (Λ : ℝ),
      BookClauses.{u} α v B σ D Λ

/-! ### The export -/

/-- The constants at one fraction: the clauses of the book, then what the later units use.
D and Λ are determined by their predicates. -/
def LineConstants (α : unitInterval) : Prop :=
  InputsExist.{u} α ∧
  ∃ (v B : ℝ → ℝ) (σ : Gaussian.Law) (_ : IsProbabilityMeasure σ) (D : ℝ≥0) (Λ : ℝ),
    BookClauses.{u} α v B σ D Λ ∧
    -- uniqueness
    (∀ D' : ℝ≥0, StepVarianceAt.{u} α D' → D' = D) ∧
    (∀ Λ' : ℝ, ResponseAt.{u} α D Λ' → Λ' = Λ) ∧
    -- the forms of the library
    CommonVelocityOn.{u} α v ∧ PhysicalScaleProps v B ∧ FixedTailBounds.{u} α v B ∧
    StationaryRoughness.{u} α (v 0) σ ∧
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ Gaussian.Mixed σ δ ∧ Gaussian.StepVariance σ δ D

/-- **The export.** The constants, their uniqueness and the forms used by the later units, at
every positive fraction. -/
def LineConstantsTarget : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → LineConstants.{u} α

/-- The export gives the statement of the book: drop the clauses after `BookClauses`. Proved in
Goe/ConstantsClosure.lean. -/
def BookOfExport : Prop := LineConstantsTarget.{u} → BookConstantsTarget.{u}

end TetrominoDeposition.Goe

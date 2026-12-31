/-
Le Chen. T:sh-order, SQ3 units W5 and W6. The response of the mean height to a slope, for a
move reward ρ in [0,1]: its covariance identity, its upper bound and its lower bound. Book,
Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.SlabLocalTarget
public import TetrominoDeposition.Endgame.CurvatureTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh

open Graphical Cell Endgame

universe u

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The centred height at zero after time s from the input X(i) + h i. -/
def tiltValue (ρ v : ℝ) (N : Ω → Counts) (s : Time) (h : ℝ) (w : Profile ℝ × Ω) : ℝ :=
  centred ρ v (N w.2) full 0 s (fun i => w.1 i + h * (i : ℝ)) 0

def slopeMean (ρ v : ℝ) (ν : Gaussian.Law) (P : Measure Ω) (N : Ω → Counts) (s : Time) (h : ℝ) :
    ℝ :=
  ∫ w, tiltValue ρ v N s h w ∂ν.prod P

/-- R_s, the second derivative of the mean at slope zero. That it exists is part of W5. -/
def slabResponse (ρ v : ℝ) (ν : Gaussian.Law) (P : Measure Ω) (N : Ω → Counts) (s : Time) : ℝ :=
  deriv (deriv (slopeMean ρ v ν P N s)) 0

/-- Cov(Γ_s(0;G), (G(r) - G(-r))²). -/
def slabGainCov (ρ v : ℝ) (ν : Gaussian.Law) (P : Measure Ω) (N : Ω → Counts) (s : Time) (r : ℕ) :
    ℝ :=
  covariance (gainAt ρ v N s 0) (fun w => deltaWalk r w.1 ^ 2) (ν.prod P)

/-- A bound for every clock space with the two tails, at all integers t ≥ t₁. -/
def OnTails (ρ v : ℝ) (b : ℝ → ℝ) (C c t₀ t₁ : ℝ)
    (Q : ∀ (Ω : Type u) [MeasurableSpace Ω], Measure Ω → (Ω → Counts) → ℕ → Prop) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → SlabTails ρ v b C c t₀ P N → ∀ t : ℕ, t₁ ≤ t → Q Ω P N t

/-- At each fixed age the mean is finite and differentiable near slope zero, and twice
differentiable there. No tail is needed. -/
def TwiceDifferentiable (ρ v : ℝ) (ν : Gaussian.Law) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → ∀ s : Time,
      (∀ᶠ h : ℝ in 𝓝 0, Integrable (tiltValue ρ v N s h) (ν.prod P) ∧
        DifferentiableAt ℝ (slopeMean ρ v ν P N s) h) ∧
      HasDerivAt (deriv (slopeMean ρ v ν P N s)) (slabResponse ρ v ν P N s) 0

/-- |d² R_t - Cov(Γ_t(0;G), (Δ_r G)²)| ≤ K b(t)³ (r/b(t)²)^(-M) for every integer r ≥ b(t)². -/
def ResponseCovariance (ρ v : ℝ) (b : ℝ → ℝ) (C c t₀ : ℝ) (ν : Gaussian.Law) (d : ℝ≥0) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ K t₁ : ℝ, 0 < K ∧
    OnTails.{u} ρ v b C c t₀ t₁ fun _ _ P N t => ∀ r : ℕ, b t ^ 2 ≤ r →
      |(d : ℝ) ^ 2 * slabResponse ρ v ν P N t - slabGainCov ρ v ν P N t r| ≤
        K * b t ^ 3 * ((r : ℝ) / b t ^ 2) ^ (-M)

def ResponseUpper (ρ v : ℝ) (b : ℝ → ℝ) (C c t₀ : ℝ) (ν : Gaussian.Law) : Prop :=
  ∃ K t₁ : ℝ, 0 < K ∧
    OnTails.{u} ρ v b C c t₀ t₁ fun _ _ P N t => slabResponse ρ v ν P N t ≤ K * b t ^ 3

/-- Two inputs chosen from the clocks and one fair coin, with displacements of both signs of
order b(t)² and rewards into (0,t) that are at most of order b(t) below t v. No independence of
the two choices is asked. -/
def SlabDirections (ρ v : ℝ) (b : ℝ → ℝ) (C c t₀ : ℝ) (P : Measure Ω) (N : Ω → Counts) : Prop :=
  let U := P.prod (bernoulliMeasure true false unitInterval.half)
  ∀ t : ℕ, t₀ ≤ t → ∃ (Z : Bool → Ω × Bool → ℤ) (Q : Bool → Ω × Bool → ℝ),
    (∀ τ, AEMeasurable (Z τ) U ∧ AEMeasurable (Q τ) U) ∧
    (∀ᵐ w ∂U, ∀ τ, (Q τ w : WithBot ℝ) ≤ best ρ (N w.1) full 0 t (Z τ w) 0) ∧
    ∀ τ : Bool, Integrable (fun w => (Z τ w : ℝ)) U ∧
      c * b t ^ 2 ≤ (if τ then 1 else -1) * ∫ w, (Z τ w : ℝ) ∂U ∧
      let E := fun w => Real.exp (c * (|(Z τ w : ℝ)| / b t ^ 2 + max (t * v - Q τ w) 0 / b t))
      Integrable E U ∧ (∫ w, E w ∂U) ≤ C

/-- The constant precedes the clock space. Those of the directions are C' and c'. -/
def ResponseLower (ρ v : ℝ) (b : ℝ → ℝ) (C c t₀ : ℝ) (ν : Gaussian.Law) : Prop :=
  ∀ C' c' t₂ : ℝ, 0 < C' → 0 < c' → ∃ k t₁ : ℝ, 0 < k ∧
    OnTails.{u} ρ v b C c t₀ t₁ fun _ _ P N t => SlabDirections ρ v b C' c' t₂ P N →
      k * b t ^ 3 ≤ slabResponse ρ v ν P N t

/-- The common hypotheses: the scale, a walk with step variance d > 0, and two parts of W4. -/
def OnWalks (Q : ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ → Gaussian.Law → ℝ≥0 → Prop) : Prop :=
  ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ (v : ℝ) (b : ℝ → ℝ) (A C c t₀ : ℝ), 1 ≤ A → 0 < C → 0 < c →
    SlabScale b A t₀ → ∀ (ν : Gaussian.Law) [IsProbabilityMeasure ν] (d : ℝ≥0), 0 < d →
      Gaussian.Walk ν d → GainMoments.{u} ρ v b C c t₀ ν → DistantInputs.{u} ρ v b C c t₀ ν →
        Q ρ v b C c t₀ ν d

/-- Unit W5. -/
def SlabResponseUpper : Prop :=
  OnWalks.{u} fun ρ v b C c t₀ ν d => TwiceDifferentiable.{u} ρ v ν ∧
    ResponseCovariance.{u} ρ v b C c t₀ ν d ∧ ResponseUpper.{u} ρ v b C c t₀ ν

/-- Unit W6. -/
def SlabResponseLower : Prop :=
  OnWalks.{u} fun ρ v b C c t₀ ν _ => ResponseLower.{u} ρ v b C c t₀ ν

end TetrominoDeposition.Sh

/-
Le Chen. Statement only: L:mix-maxima and L:mix-a26, the averages of
squared increments of the stationary profile and the comparison of its maxima with those of a
Gaussian walk, with constants common to all fractions 0 < α ≤ 1. Book, Chapter 19,
E:mix-35.
-/
module

public import TetrominoDeposition.Mix.MixedTarget
public import TetrominoDeposition.Mix.ShortfallTarget
public import TetrominoDeposition.Mix.RestrictTarget

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical (Profile)
open Ages (Diagram)
open Gaussian (offered radius Walk StepBound SquaresBound BlocksBound)

/-- The comparison of squares inside the proof of L:mix-maxima. On m adjacent intervals of length
l ≤ m^p the normalized increments of the profile are close to variables Y with bounded fourth
moments, independent when their indices differ by more than 3 + √m/4. For each power p the
constant and the first m are chosen before the space, the fraction and the site. -/
def UniformBlocks.{v} : Prop :=
  ∀ p : ℕ, ∃ (C : ℝ) (m₀ : ℕ), 0 < C ∧ 1 ≤ m₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (ν : Measure (Profile ℝ)),
      X.FlatLimit ν → BlocksBound.{v} ν p C m₀

/-- The step in time. The flat score is restricted to near paths (G2) and compared with the
evolved profile by E:mix-12. The mixed moment is not used. -/
def BlocksSupply.{v} : Prop :=
  UniformScale.{v} → UniformFlatOscillation.{v} → UniformProfileUpper.{v} →
    UniformProfileGradient.{v} → UniformRestriction.{v} → UniformBlocks.{v}

/-- The two expected maxima over I with the offers f exist and differ by at most ε. -/
def MaxClose (μ ξ : Gaussian.Law) (I : Finset ℤ) (hI : I.Nonempty) (f : ℤ → ℝ) (ε : ℝ) : Prop :=
  Integrable (offered I hI f) μ ∧ Integrable (offered I hI f) ξ ∧
    |(∫ P, offered I hI f P ∂μ) - ∫ P, offered I hI f P ∂ξ| ≤ ε

/-- **L:mix-maxima** and **L:mix-a26** in sticky units. Each flat limit ν has one variance D per
step, between bounds lo and hi common to all fractions. With this D: the variance at length l is
D l up to V l^(1-δ); the average of squares E:mix-38 holds at every length; and for the walk ξ of
variance D the expected maxima differ by at most C √r r^(-ρ) on [-r,r], and by at most K A s^(-e)
at the sites within s^γ A² of zero (E:mix-35), where A is the scale at the age s. The sites I and
the real offers f are arbitrary. -/
def UniformMaxima.{v} : Prop :=
  ∃ (lo hi : ℝ≥0) (δ V Q ρ C γ e K s₀ : ℝ), 0 < lo ∧ lo ≤ hi ∧ 0 < δ ∧ δ ≤ 1/2 ∧ 0 < V ∧ 0 < Q ∧
    0 < ρ ∧ 0 < C ∧ 0 < γ ∧ 0 < e ∧ 0 < K ∧ 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (ν : Measure (Profile ℝ)), X.FlatLimit ν →
      ∃ D : ℝ≥0, lo ≤ D ∧ D ≤ hi ∧ StepBound ν δ D V ∧ SquaresBound ν D (δ/8) Q 1 ∧
        ∀ (ξ : Gaussian.Law) [IsProbabilityMeasure ξ], Walk ξ D →
          (∀ r : ℕ, 1 ≤ r → ∀ (I : Finset ℤ) (hI : I.Nonempty), I ⊆ radius r → ∀ f : ℤ → ℝ,
            MaxClose ν ξ I hI f (C * Real.sqrt r * (r:ℝ) ^ (-ρ))) ∧
          ∀ s A : ℝ, s₀ ≤ s → IsScale X s A → ∀ (I : Finset ℤ) (hI : I.Nonempty),
            (∀ i ∈ I, |(i:ℝ)| ≤ s ^ γ * A ^ 2) → ∀ f : ℤ → ℝ,
              MaxClose ν ξ I hI f (K * A * s ^ (-e))

/-- The unit G3 from the scale, the two halves of L:mix-profile, E:mix-12, G2 and G1. -/
def MaximaSupply.{v} : Prop :=
  UniformScale.{v} → UniformFlatOscillation.{v} → UniformProfileUpper.{v} →
    UniformProfileLower.{v} → UniformProfileGradient.{v} → UniformRestriction.{v} →
      UniformMixed.{v} → UniformMaxima.{v}

end TetrominoDeposition.Mix

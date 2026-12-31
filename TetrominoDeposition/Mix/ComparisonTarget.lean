/-
Le Chen. Statement only: L:mix-comparison (E:mix-11, E:mix-12), paths of
both directions, a common start for two outputs and the comparison of the stationary profile
with the flat one, with constants common to all fractions 0 < α ≤ 1. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.DisplacementTarget
public import TetrominoDeposition.Mix.GapTarget
public import TetrominoDeposition.Cell.SplitCopies

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Graphical (Profile Time)
open Ages (Diagram)

/-- **E:mix-11** in sticky units. For each sign τ a start Z τ of a path to the output 0, chosen by
F from the record of (0,s] and one uniform variable shared by both signs. Its score Q τ is that of
the best path from Z τ to 0. The mean displacement is at least v₁ A² in the direction τ, and the
displacement over A² and the loss over A have a common exponential moment. The choice F precedes
the space, so that it can be used at every site and on every fresh interval. -/
def UniformDirections.{v} : Prop :=
  ∃ v₁ c C s₀ : ℝ, 0 < v₁ ∧ 0 < c ∧ 0 < C ∧ 1 ≤ s₀ ∧
    ∀ α : unitInterval, 0 < (α:ℝ) → ∀ s A : ℝ, s₀ ≤ s →
      ∃ F : Bool → Cell.Catalogue × ℝ → ℤ, (∀ τ, Measurable (F τ)) ∧
        (∀ τ x x' θ, Cell.atCut (s / (α:ℝ)).toNNReal x = Cell.atCut (s / (α:ℝ)).toNNReal x' →
          F τ (x, θ) = F τ (x', θ)) ∧
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (U : S → ℝ), X.α = α →
          IsScale X s A → HasLaw U (volume.restrict (Icc (0:ℝ) 1)) X.law →
          IndepFun (fun ω => (X.N ω, X.B ω)) U X.law → ∀ τ : Bool,
            let Z := fun ω => F τ ((X.N ω, Cell.marks (X.B ω)), U ω)
            ∃ Q : S → ℝ, (∀ᵐ ω ∂X.law, X.HasScore 0 s 0 (Z ω) 0 ω (Q ω)) ∧
              Integrable (fun ω => (Z ω : ℝ)) X.law ∧
              v₁ * A ^ 2 ≤ (if τ then 1 else -1) * ∫ ω, (Z ω : ℝ) ∂X.law ∧
              let E := fun ω => Real.exp (c * (|(Z ω : ℝ)| / A ^ 2 +
                max 0 (s * X.speed 0 - Q ω) / A))
              Integrable E X.law ∧ ∫ ω, E ω ∂X.law ≤ C

section Diagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- One start x for the outputs 0 and m at the sticky age s, read from the space of X itself. On E
the start reaches both outputs, and each of the two best paths from it loses at most L against the
flat score at its output. The loss L has mean at most K on E, and E fails with probability at most
ε. -/
def CommonStart (s : ℝ) (m : ℤ) (K ε : ℝ) : Prop :=
  ∃ (E : Set S) (x : S → ℤ) (L : S → ℝ), MeasurableSet E ∧ Measurable x ∧ Integrable L X.law ∧
    (∀ ω ∈ E, ∃ p q : ℝ, X.HasScore 0 s 0 (x ω) 0 ω p ∧ X.HasScore 0 s 0 (x ω) m ω q ∧
      X.score 0 s 0 0 ω - p ≤ L ω ∧ X.score 0 s 0 m ω - q ≤ L ω) ∧
    ∫ ω in E, L ω ∂X.law ≤ K ∧ X.law.real Eᶜ ≤ ε

end Diagram

/-- The common start of L:mix-comparison: at distance m = ⌊f A²⌋ ≥ 1 it exists except on an event of
probability at most s⁻¹⁰, with a loss of mean at most K A. -/
def UniformCommonStart.{v} : Prop :=
  ∃ f K s₀ : ℝ, 0 < f ∧ f ≤ 1 ∧ 0 < K ∧ 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s A : ℝ), s₀ ≤ s → IsScale X s A →
      1 ≤ ⌊f * A ^ 2⌋ ∧ CommonStart X s ⌊f * A ^ 2⌋ (K * A) (1 / s ^ 10)

/-- **E:mix-12.** The stationary profile, drawn from any flat limit ν independent of the clocks and
evolved on them without pinning, and the flat score differ in their gradient at every bond by at
most K / A in mean, for the product of ν and the law of the clocks. -/
def UniformProfileGradient.{v} : Prop :=
  ∃ K s₀ : ℝ, 0 < K ∧ 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (ν : Measure (Profile ℝ)) (s A : ℝ),
      X.FlatLimit ν → s₀ ≤ s → IsScale X s A → ∀ i : ℤ,
        let V := fun z : Profile ℝ × S =>
          (X.evolve s z.1 z.2 (i+1) - X.evolve s z.1 z.2 i) -
            (X.score 0 s 0 (i+1) z.2 - X.score 0 s 0 i z.2)
        Integrable V (ν.prod X.law) ∧ ∫ z, |V z| ∂ν.prod X.law ≤ K / A

/-- **L:mix-comparison**, all three assertions. -/
def UniformComparison.{v} : Prop :=
  UniformDirections.{v} ∧ UniformCommonStart.{v} ∧ UniformProfileGradient.{v}

/-- The unit B8. The gap of the speed gives the first ages common to all fractions. The gain of
L:mix-n-g02 and the lower bound for the profile are not used. -/
def PathComparisonSupply.{v} : Prop :=
  UniformGap.{v} → UniformFlatOscillation.{v} → UniformProfileUpper.{v} →
    UniformDisplacement.{v} → UniformComparison.{v}

end TetrominoDeposition.Mix

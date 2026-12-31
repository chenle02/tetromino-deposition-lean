/-
Le Chen. Statement only: L:mix-motion (E:mix-41, E:mix-42) and L:mix-a31,
the motion of all paths on a common event and the loss in a strip, in sticky units, with
constants common to all fractions 0 < α ≤ 1. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ShortfallTarget
public import TetrominoDeposition.Cell.PhysicalModulusTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Graphical (Counts Marks Route)
open Cell (marks modCutPos modSlab)
open Ages (Diagram)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- A path on the sticky interval (e, e+t], read backward from the output y to the input x. Its
steps are cs, and its launches, both layers counted, are q in number. -/
def pathOn (e t : ℝ) (ω : S) (cs : List ℤ) (x y q : ℤ) : Prop :=
  Route (X.N ω) (marks (X.B ω)) (X.physical e) y
    (Ioc (X.physical e) (X.physical (e + t))) cs x q

/-- The path is at the site p at the backward sticky age l, 0 ≤ l ≤ t. The flag b tells the two
layers apart: `false` is before the decision at that age, `true` is after it. -/
def siteOn (e t : ℝ) (ω : S) (cs : List ℤ) (x y q : ℤ) (l : ℝ) (b : Bool) (p : ℤ) : Prop :=
  modCutPos (X.N ω) (marks (X.B ω)) (X.physical e) (X.physical (e + t)) cs x y q
    (X.physical (e + t - l)) b p

/-- V = (Q - t g) / A, where Q is the reward of the path with the S mean removed. -/
def pathValue (t A : ℝ) (q : ℤ) : ℝ := (X.d * q - X.drift * t - t * X.speed 0) / A

/-- The record of the clocks and marks of the sticky interval (e, e+t]. -/
def slabRecord (e t : ℝ) (ω : S) : Counts × Marks :=
  modSlab (X.N ω) (marks (X.B ω)) (X.physical e) (X.physical (e + t))

/-- The path stays in the closed strip of half width 4 ζ A² around the line that starts at z and
moves by A² over the age t. Both layers count at every age. -/
def inMovingStrip (e t A ζ z : ℝ) (ω : S) (cs : List ℤ) (x y q : ℤ) : Prop :=
  ∀ l ∈ Icc 0 t, ∀ (b : Bool) (p : ℤ), siteOn X e t ω cs x y q l b p →
    |(p:ℝ) - z - l * A ^ 2 / t| ≤ 4 * ζ * A ^ 2

/-- The values V of the paths in the strip, both ends free, and the cutoff -M. -/
def stripValues (e t A ζ M z : ℝ) (ω : S) : Set ℝ :=
  insert (-M) {u | ∃ (x y q : ℤ) (cs : List ℤ), pathOn X e t ω cs x y q ∧
    inMovingStrip X e t A ζ z ω cs x y q ∧ u = pathValue X t A q}

end OneDiagram

/-- **E:mix-41.** With A the scale at the age t, one variable Z ≥ 0 per interval (e, e+t] and centre
z serves all paths that start (backward) within A² of z, all ages and both layers. It bounds V with
a price for the distance from the start, and V with a price for the motion between two ages, and
its tail is exponential. Z reads only the clocks of its interval. -/
def UniformMotion.{v} : Prop :=
  ∃ a c F σ t₀ : ℝ, 0 < a ∧ a ≤ 1 / 4 ∧ 0 < c ∧ 0 < F ∧ 0 < σ ∧ 1 ≤ t₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₀ ≤ t → IsScale X t A →
      ∀ e z : ℝ, 0 ≤ e → ∃ G : Counts × Marks → ℝ, Measurable G ∧
        let Z := fun ω => G (slabRecord X e t ω)
        (∀ ω, 0 ≤ Z ω) ∧
        (∀ h : ℝ, 0 ≤ h → X.law.real {ω | h < Z ω} ≤ F * Real.exp (-(σ * h))) ∧
        ∀ᵐ ω ∂X.law, ∀ (cs : List ℤ) (x y q : ℤ), pathOn X e t ω cs x y q →
          |(y:ℝ) - z| ≤ A ^ 2 →
          (∀ l ∈ Icc 0 t, ∀ (b : Bool) (p : ℤ), siteOn X e t ω cs x y q l b p →
            pathValue X t A q + c * (|(p:ℝ) - y| / A ^ 2) ≤ Z ω) ∧
          ∀ l l' : ℝ, 0 ≤ l → l ≤ l' → l' ≤ t → ∀ (b b' : Bool) (p p' : ℤ),
            siteOn X e t ω cs x y q l b p → siteOn X e t ω cs x y q l' b' p' →
              pathValue X t A q +
                c * (|(p':ℝ) - p| / (A ^ 2 * ((l' - l + 1) / t) ^ a)) ≤ Z ω

/-- **E:mix-42.** For every exponent q and every price τ of the range there are a bound D and a
first age, common to all fractions, for the exponential moment of sup (V + τ R) over all paths that
start within A² of z. The supremum is stated through a measurable bound H, which reads only the
clocks of its interval, so bounds over disjoint intervals are independent. -/
def UniformMotionMoments.{v} : Prop :=
  ∀ κ τ : ℝ, 0 < κ → 0 < τ → ∃ D t₁ : ℝ, 0 < D ∧ 1 ≤ t₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
      ∀ e z : ℝ, 0 ≤ e → ∃ G : Counts × Marks → ℝ, Measurable G ∧
        let H := fun ω => G (slabRecord X e t ω)
        (∀ᵐ ω ∂X.law, ∀ (cs : List ℤ) (x y q : ℤ), pathOn X e t ω cs x y q →
          |(y:ℝ) - z| ≤ A ^ 2 → ∀ l ∈ Icc 0 t, ∀ (b : Bool) (p : ℤ),
            siteOn X e t ω cs x y q l b p →
              pathValue X t A q + τ * (|(p:ℝ) - y| / A ^ 2) ≤ H ω) ∧
        Integrable (fun ω => Real.exp (κ * H ω)) X.law ∧
        ∫ ω, Real.exp (κ * H ω) ∂X.law ≤ D

/-- **L:mix-a31.** The cutoff M₀, the width ζ₀, the bound C and the first age come first. Each
M ≥ M₀ has its exponent θ and its loss δ. They serve every width ζ ≤ ζ₀, every fraction, interval
and centre. Y is the largest value of V in the strip, or -M. The last clause bounds V for all paths
that start within A² of z, at the same exponent. Y and H read only the clocks of the interval. -/
def UniformStripLoss.{v} : Prop :=
  ∃ M₀ ζ₀ C t₁ : ℝ, 1 ≤ M₀ ∧ 0 < ζ₀ ∧ ζ₀ ≤ 1 / 16 ∧ 0 < C ∧ 1 ≤ t₁ ∧ ∀ M : ℝ, M₀ ≤ M →
    ∃ θ δ : ℝ, 0 < θ ∧ 0 < δ ∧ δ < 1 ∧ ∀ ζ : ℝ, 0 < ζ → ζ ≤ ζ₀ →
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
        ∀ e z : ℝ, 0 ≤ e →
          (∃ G : Counts × Marks → ℝ, Measurable G ∧
            let Y := fun ω => G (slabRecord X e t ω)
            (∀ᵐ ω ∂X.law, IsGreatest (stripValues X e t A ζ M z ω) (Y ω)) ∧
            Integrable (fun ω => Real.exp (θ * Y ω)) X.law ∧
            ∫ ω, Real.exp (θ * Y ω) ∂X.law ≤ 1 - δ) ∧
          ∃ G : Counts × Marks → ℝ, Measurable G ∧
            let H := fun ω => G (slabRecord X e t ω)
            (∀ᵐ ω ∂X.law, ∀ (cs : List ℤ) (x y q : ℤ), pathOn X e t ω cs x y q →
              |(y:ℝ) - z| ≤ A ^ 2 → pathValue X t A q ≤ H ω) ∧
            Integrable (fun ω => Real.exp (θ * H ω)) X.law ∧
            ∫ ω, Real.exp (θ * H ω) ∂X.law ≤ C

/-- L:mix-motion. The cost of a stay (L:mix-redraw) is a theorem and is not named here. -/
def MotionSupply.{v} : Prop :=
  UniformScale.{v} → UniformDisplacement.{v} → UniformScaleRatio.{v} →
    UniformMotion.{v} ∧ UniformMotionMoments.{v}

/-- L:mix-a31, from the first bound of L:mix-motion. -/
def StripLossSupply.{v} : Prop :=
  UniformScale.{v} → UniformFlatOscillation.{v} → UniformDisplacement.{v} →
  UniformDeviation.{v} → UniformMotion.{v} → UniformStripLoss.{v}

end TetrominoDeposition.Mix

/-
Le Chen. Statement only: L:mix-a9 (E:mix-13, the shortfall, E:mix-14) and
P:mix-u-p, P:mix-c2 (E:mix-u-p-P), with constants common to all fractions 0 < α ≤ 1. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ScaleTarget
public import TetrominoDeposition.Mix.ComparisonTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Graphical (Profile)
open Ages (Diagram)

/-- E:mix-13. The mean deviation and the standard deviation of the flat score are both of the order
of the scale. `X.fluct s 0` is E|G_s(0,0) - E G_s(0,0)|. -/
def UniformDeviation.{v} : Prop :=
  ∃ c D s₀ : ℝ, 0 < c ∧ 0 < D ∧ 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s A : ℝ), s₀ ≤ s → IsScale X s A →
      MemLp (X.score 0 s 0 0) 2 X.law ∧ c * A ≤ X.fluct s 0 ∧
      X.fluct s 0 ≤ Real.sqrt (variance (X.score 0 s 0 0) X.law) ∧
      Real.sqrt (variance (X.score 0 s 0 0) X.law) ≤ D * A

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- Every path on the interval (e, e+s] that ends within D A² of the site z has a score of at most
s g - δ A - η |x - y| / A. The start x is free, and a tie is included. -/
def shortfallOn (e s A δ η D : ℝ) (z : ℤ) : Set S :=
  {ω | ∀ (x y : ℤ) (q : ℝ), |(y:ℝ) - z| ≤ D * A ^ 2 → X.HasScore e s 0 x y ω q →
    q - s * X.speed 0 + η * |(x:ℝ) - y| / A ≤ -(δ * A)}

end OneDiagram

/-- The shortfall of L:mix-a9. The gain δ, the penalty η and the first age are chosen first. Then
each width factor D has its own probability p, and only then come the space, the fraction, the
interval of time and the centre z. The book has e = 0 and z = 0. A lower bound for the measure of a
set says little if the set is not measurable, so this is part of the statement. -/
def UniformShortfall.{v} : Prop :=
  ∃ δ η s₀ : ℝ, 0 < δ ∧ 0 < η ∧ 1 ≤ s₀ ∧ ∀ D : ℝ, 1 ≤ D → ∃ p : ℝ, 0 < p ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s A : ℝ), s₀ ≤ s → IsScale X s A →
      ∀ (e : ℝ) (z : ℤ), 0 ≤ e →
        NullMeasurableSet (shortfallOn X e s A δ η D z) X.law ∧
        p ≤ X.law.real (shortfallOn X e s A δ η D z)

/-- E:mix-14. The scale grows at least like a power of the age, and at most like its root. -/
def UniformScaleRatio.{v} : Prop :=
  ∃ a s₀ : ℝ, 0 < a ∧ 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r s A B : ℝ), s₀ ≤ r → r ≤ s →
      IsScale X r A → IsScale X s B →
      (s / r) ^ a / 2 ≤ B / A ∧ B / A ≤ Real.sqrt (s / r)

/-- **L:mix-a9** in sticky units. The profile, its lower bound included, the displacement (B7) and
the coupling of the two profiles (B8) are the inputs. -/
def DeviationSupply.{v} : Prop :=
  UniformScale.{v} → UniformFlatOscillation.{v} → UniformProfileUpper.{v} →
  UniformProfileLower.{v} → UniformDisplacement.{v} → UniformProfileGradient.{v} →
    UniformDeviation.{v} ∧ UniformShortfall.{v} ∧ UniformScaleRatio.{v}

/-- **E:mix-u-p-P** with one set of constants. Each diagram has a flat limit, and every flat limit
is a stationary profile with these bounds. The bounds in time hold from the common age s₀ on, where
the scale exists and is unique. -/
def UniformProfileEstimates.{v} : Prop :=
  ∃ (h c a D s₀ : ℝ) (O : ℕ → ℝ), 0 < h ∧ 0 < c ∧ 0 < a ∧ 0 < D ∧ 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
      (∃ ν, X.FlatLimit ν) ∧
      (∀ ν, X.FlatLimit ν → X.Invariant ν ∧
        (∀ m : ℕ, 1 ≤ m → Integrable (fun P => |P m|) ν ∧ h * Real.sqrt m ≤ ∫ P, |P m| ∂ν) ∧
        ∀ (q m : ℕ) (y : ℤ), 1 ≤ q → 1 ≤ m →
          Integrable (fun P => Gaussian.oscillation m y P ^ q) ν ∧
          ∫ P, Gaussian.oscillation m y P ^ q ∂ν ≤ O q * (m:ℝ) ^ ((q:ℝ) / 2)) ∧
      (∀ r : ℝ, 0 ≤ r → ∀ (q m : ℕ) (y : ℤ), 1 ≤ q → 1 ≤ m →
        let osc := fun ω => Gaussian.oscillation m y (fun i => X.score 0 r 0 i ω)
        Integrable (fun ω => osc ω ^ q) X.law ∧ ∫ ω, osc ω ^ q ∂X.law ≤ O q * (m:ℝ) ^ ((q:ℝ) / 2)) ∧
      (∀ s : ℝ, s₀ ≤ s → ∃! A : ℝ, IsScale X s A) ∧
      (∀ s A : ℝ, s₀ ≤ s → IsScale X s A →
        MemLp (X.score 0 s 0 0) 2 X.law ∧ c * A ≤ X.fluct s 0 ∧
        X.fluct s 0 ≤ Real.sqrt (variance (X.score 0 s 0 0) X.law) ∧
        Real.sqrt (variance (X.score 0 s 0 0) X.law) ≤ D * A) ∧
      ∀ r s A B : ℝ, s₀ ≤ r → r ≤ s → IsScale X r A → IsScale X s B →
        (s / r) ^ a / 2 ≤ B / A ∧ B / A ≤ Real.sqrt (s / r)

/-- **P:mix-u-p**: the estimates and the shortfall from the inputs still named in plan (c).
P:mix-c2 is the conclusion without hypotheses, once each input is a theorem. -/
def ProfileEstimatesSupply.{v} : Prop :=
  UniformGap.{v} → UniformSpatialMoments.{v} → UniformEarlyMoments.{v} → UniformSetGain.{v} →
  UniformDisplacement.{v} → UniformProfileGradient.{v} →
    UniformProfileEstimates.{v} ∧ UniformShortfall.{v}

end TetrominoDeposition.Mix

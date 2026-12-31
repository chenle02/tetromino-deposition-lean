/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.BondsTarget
public import TetrominoDeposition.Cell.FreshTarget
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- A launch after subtracting the affine start. The time unit is physical.
Sticky launches can take a neighbour instead of earning one at the same site. -/
def siteLaunch (u : ℝ) (p : Tag) (h : Profile ℝ) : Profile ℝ :=
  let i := p.1
  let stay := h i + 1
  Function.update h i
    (if p.2 then max stay (max (h (i+1) + u) (h (i-1) - u)) else stay)

/-- The readout can be a maximum of shifted coordinates. Adding the same
constant everywhere adds it to the readout. The site set can overestimate
the coordinates on which the readout depends. -/
structure LocalRead (A : Finset ℤ) (F : Profile ℝ → ℝ) : Prop where
  nonempty : A.Nonempty
  measurable : Measurable F
  agrees : ∀ f g, EqOn f g (A : Set ℤ) → F f = F g
  mono : Monotone F
  add_const : ∀ f c, F (fun i => f i + c) = F f + c

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Time is restricted to t ≥ 0 in the statement. No drift is subtracted. -/
def scoreProfile (N : Ω → Counts) (B : Ω → Bits) (u t : ℝ) (ω : Ω) (i : ℤ) : ℝ :=
  scoreFromZero N (marks ∘ B) .output u i t.toNNReal ω

def readMean (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (u : ℝ)
    (F : Profile ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, F (scoreProfile N B u t ω) ∂P

/-- An extra launch acts on the readout by composition on the right. -/
def localGenerator (α : unitInterval) (u : ℝ) (A : Finset ℤ)
    (E : (Profile ℝ → ℝ) → ℝ) (F : Profile ℝ → ℝ) : ℝ :=
  ∑ p ∈ A ×ˢ (Finset.univ : Finset Bool),
    (intensity α p.2 : ℝ) * (E (F ∘ siteLaunch u p) - E F)

def GeneratorFormula (α : unitInterval) (P : Measure Ω) (N : Ω → Counts)
    (B : Ω → Bits) (u : ℝ) (A : Finset ℤ) (F : Profile ℝ → ℝ) : Prop :=
  let E := readMean P N B u
  ContinuousOn (E F) (Ici 0) ∧
  ∀ t : ℝ, 0 ≤ t → Integrable (F ∘ scoreProfile N B u t) P ∧
    HasDerivWithinAt (E F) (localGenerator α u A (fun G => E G t) F) (Ici t) t

/-- Generator for the mean and exponential moments, with a uniform bound
on the gain of the mean at a single launch. One cell, fixed α, on the line. -/
def ScoreGenerator.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
    ∀ (u : ℝ) (A : Finset ℤ) (F : Profile ℝ → ℝ), LocalRead A F →
      GeneratorFormula α P N B u A F ∧
      (∀ θ : ℝ, GeneratorFormula α P N B u A (fun h => Real.exp (θ * F h))) ∧
      ∀ (p : Tag) (t : ℝ), 0 ≤ t →
        let a := readMean P N B u (F ∘ siteLaunch u p) t - readMean P N B u F t
        0 ≤ a ∧ a ≤ 1 + 2 * (bondCost α + |u|)

end TetrominoDeposition.Cell

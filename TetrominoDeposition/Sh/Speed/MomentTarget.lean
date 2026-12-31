/-
Le Chen. Intermediate statements for the line part of L:velocity-comparison. Book,
Chapters 5 and 20. Adapt the local observation argument of Chapter 14 to arbitrary interacting
jars in physical time.
-/
module

public import TetrominoDeposition.Sh.Speed.Target
public import TetrominoDeposition.Cell.GeneratorTarget

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Function

namespace TetrominoDeposition.Sh.Speed

open Graphical

/-- Apply the launch to the profile with its affine start restored, then remove it again. -/
def launch (u : ℝ) (p : ℤ × Mark) (f : Profile ℝ) (i : ℤ) : ℝ :=
  if i - p.1 ∈ footprint p.2 then
    Cell.realStep p.2 (i - p.1) (fun c => f (p.1 + c) + u * ((p.1 + c : ℤ) : ℝ)) - u * i
  else f i

/-- Every possible anchor writing a site of A is included once. -/
def anchors (A : Finset ℤ) := A.biUnion fun i => Finset.Icc (i - 3) i

/-- Old support enlarged by the six possible input columns of one launch. -/
def expanded (A : Finset ℤ) (p : ℤ × Mark) := A ∪ Finset.Icc (p.1 - 1) (p.1 + 4)

variable {Ω : Type*} [MeasurableSpace Ω]

def profile (N : Ω → Counts) (B : Ω → Marks) (u t : ℝ) (ω : Ω) (i : ℤ) :=
  Cell.scoreFromZero N B .output u i t.toNNReal ω

def mean (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks) (u : ℝ)
    (F : Profile ℝ → ℝ) (t : ℝ) := ∫ ω, F (profile N B u t ω) ∂P

/-- K2b1. Stability of local observations and uniform mean gain of a single launch.
D also bounds the gain on the zero profile. -/
def LaunchControl.{w} : Prop :=
  (∀ (u : ℝ) (A : Finset ℤ) (F : Profile ℝ → ℝ), Cell.LocalRead A F →
    ∀ p, Cell.LocalRead (expanded A p) (F ∘ launch u p)) ∧
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ U : ℝ, 0 ≤ U → ∃ D : ℝ, 1 ≤ D ∧
    ∀ u : ℝ, |u| ≤ U → ∀ (A : Finset ℤ) (F : Profile ℝ → ℝ), Cell.LocalRead A F →
    ∀ p : ℤ × Mark, (F ∘ launch u p) 0 - F 0 ∈ Icc (0 : ℝ) D ∧
    ∀ (S : Type w) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Marks), Inputs μ P N B →
    ∀ t : ℝ, 0 ≤ t →
      mean P N B u (F ∘ launch u p) t - mean P N B u F t ∈ Icc (0 : ℝ) D

def generator (μ : Measure Mark) (u : ℝ) (A : Finset ℤ)
    (E : (Profile ℝ → ℝ) → ℝ) (F : Profile ℝ → ℝ) : ℝ :=
  ∑ p ∈ anchors A ×ˢ (Finset.univ : Finset Mark),
    μ.real {p.2} * (E (F ∘ launch u p) - E F)

def Formula (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (u : ℝ) (A : Finset ℤ) (F : Profile ℝ → ℝ) : Prop :=
  let E := mean P N B u
  ContinuousOn (E F) (Ici 0) ∧
  ∀ t : ℝ, 0 ≤ t → Integrable (F ∘ profile N B u t) P ∧
    HasDerivWithinAt (E F) (generator μ u A (fun G => E G t) F) (Ici t) t

/-- K2b2. Generator identities for the mean and for exponential observations.
Only the deterministic stability clause of K2b1 is used as an input. -/
def GeneratorSupply.{w} : Prop :=
  (∀ (u : ℝ) (A : Finset ℤ) (F : Profile ℝ → ℝ), Cell.LocalRead A F →
    ∀ p, Cell.LocalRead (expanded A p) (F ∘ launch u p)) →
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    ∀ (S : Type w) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Marks), Inputs μ P N B →
    ∀ (u : ℝ) (A : Finset ℤ) (F : Profile ℝ → ℝ), Cell.LocalRead A F →
      Formula μ P N B u A F ∧ ∀ θ : ℝ, Formula μ P N B u A (fun f => Real.exp (θ * F f))

/-- Physical exponential moments of the centred score. -/
def CenteredMoments.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ U : ℝ, 0 ≤ U → ∃ D : ℝ, 1 ≤ D ∧
    ∀ (S : Type w) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Marks), Inputs μ P N B →
    ∀ u : ℝ, |u| ≤ U → ∀ (z : ℤ) (t : Time) (θ : ℝ), |θ| ≤ 1 / (2 * D) →
      let X := Cell.scoreFromZero N B .output u z t
      let Y := fun ω => Real.exp (θ * (X ω - ∫ η, X η ∂P))
      Integrable Y P ∧ (∫ ω, Y ω ∂P) ≤ Real.exp (D ^ 2 * θ ^ 2 * t)

/-- K2b3. Local generator comparison, then centring. -/
def MomentsFromGenerator.{w} : Prop :=
  LaunchControl.{w} → GeneratorSupply.{w} → CenteredMoments.{w}

/-- K2b4. Doubling and the two tails, then passage to normalized time. -/
def ComparisonFromMoments.{w} : Prop := CenteredMoments.{w} → Comparison.{w}

end TetrominoDeposition.Sh.Speed

/-
Le Chen. Invariant relative profiles and finite second moment. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.ResetTarget
public import TetrominoDeposition.Ring.SpreadTarget
public import TetrominoDeposition.Ring.UnitSpeed
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L]

abbrev Stream (L : ℕ) := ℕ → Letter L

def streamLaw (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ] :=
  Measure.infinitePi (fun _ : ℕ => letterLaw L μ)

def evolve (n : ℕ) (p : Surface L × Stream L) : Surface L :=
  relative (run ((List.range n).map p.2) p.1)

def countTransition (μ : Measure Mark) [IsProbabilityMeasure μ] (n : ℕ) (π : Measure (Surface L)) :=
  (π.prod (streamLaw L μ)).map (evolve n)

def timeTransition (μ : Measure Mark) [IsProbabilityMeasure μ] (t : Time) (π : Measure (Surface L)) :=
  Measure.sum fun n : ℕ => poissonMeasure (L*t) {n} • countTransition μ n π

def Based (π : Measure (Surface L)) : Prop :=
  IsProbabilityMeasure π ∧ ∀ᵐ h ∂π, h 0 = 0

def Stationary (μ : Measure Mark) [IsProbabilityMeasure μ] (π : Measure (Surface L)) : Prop :=
  Based π ∧ countTransition μ 1 π = π

def TimeStationary (μ : Measure Mark) [IsProbabilityMeasure μ] (π : Measure (Surface L)) : Prop :=
  Based π ∧ ∀ t : Time, timeTransition μ t π = π

/-- The invariant probability on real profiles based at zero. Both uniqueness
assertions range over all such laws, without moment restrictions. -/
def InvariantProfile : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
    0 < interactionMass μ →
      ∃ π : Measure (Surface L), Stationary μ π ∧
        (∀ n, countTransition μ n π = π) ∧ TimeStationary μ π ∧
        (∀ τ, Stationary μ τ → τ = π) ∧ (∀ τ, TimeStationary μ τ → τ = π) ∧
        Spread μ π id

end TetrominoDeposition.Ring

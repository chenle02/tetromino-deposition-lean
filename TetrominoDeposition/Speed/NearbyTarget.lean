/-
Le Chen. Scores at nearby slopes inside an affine interval of the speed, a step in the proof
of L:power-affine-paths. Book, Chapter 14 (E:power-affine-score,
E:power-affine-size).
-/
module

public import TetrominoDeposition.Speed.AffineTimesTarget
public import TetrominoDeposition.Cell.ConcentrationTarget
public import TetrominoDeposition.Cell.VelocityTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Speed

open Graphical Cell

variable {S : Type*} [MeasurableSpace S]

/-- Z_s^θ(y) of E:power-affine-score: the incoming score at slope u + θ,
output y, window (0,s], minus s (g(u) + νθ). Physical time and slope. -/
def affineScore (P : Measure S) (N : S → Counts) (B : S → Bits) (u ν θ : ℝ) (y : ℤ)
    (s : Time) (ω : S) : ℝ :=
  scoreFromZero N (marks ∘ B) .output (u + θ) y s ω -
    (s : ℝ) * (velocity P N (marks ∘ B) u + ν * θ)

/-- m(j) = E|Z_j^0(0)| at real durations, read at j.toNNReal; then
a = `recordSize m` and D = `horizonScale m` (E:power-affine-size). -/
def affineMean (P : Measure S) (N : S → Counts) (B : S → Bits) (u : ℝ) (j : ℝ) : ℝ :=
  ∫ ω, |affineScore P N B u 0 0 0 j.toNNReal ω| ∂P

/-- Conditional on an affine piece of the speed: if g is affine with slope ν on [u − h, u + h],
the centred scores at slopes u + θ, |θ| ≤ h, have first moments at most C D(T) for every
duration s ≤ T and every output site, with C absolute. No model is known to have such a piece;
the consumer is clause A, whose own hypothesis is an affine interval. -/
def NearbySlopes.{v} : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
    ∀ u ν h : ℝ, 0 < h →
      (∀ θ : ℝ, |θ| ≤ h →
        velocity P N (marks ∘ B) (u + θ) = velocity P N (marks ∘ B) u + ν * θ) →
    ∀ T : ℝ, 1 ≤ T → ∀ s : Time, (s : ℝ) ≤ T → ∀ θ : ℝ, |θ| ≤ h → ∀ y : ℤ,
      Integrable (affineScore P N B u ν θ y s) P ∧
      ∫ ω, |affineScore P N B u ν θ y s ω| ∂P ≤ C * horizonScale (affineMean P N B u) T

end TetrominoDeposition.Speed

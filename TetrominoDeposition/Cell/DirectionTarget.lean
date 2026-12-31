/-
Le Chen. Two choices of direction from a single output. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Ring.Join.Target
public import TetrominoDeposition.Cell.IntervalPenalty
public import TetrominoDeposition.Shells.Variables.Scales

@[expose] public section
noncomputable section

open MeasureTheory Filter Set

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The three physical tests at zero slope. The same clocks are read
at both tilts. All centering uses the speed at slope zero. -/
def directionTests (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
    (v : ℝ) (t : Time) (η h K : ℝ) : Prop :=
  let S := scoreFromZero N (marks ∘ M) .output
  let Y := fun ω => sSup ((fun i : ℤ => max (S 0 i t ω - (t:ℝ)*v) 0) ''
    {i : ℤ | |(i:ℝ)| ≤ K/h})
  (∀ s : Time, s ≤ t → (∫ ω, |S 0 0 s ω - (s:ℝ)*v| ∂P) ≤ K) ∧
  Integrable (fun ω => Y ω ^ 2) P ∧
  (∫ ω, Y ω ^ 2 ∂P) ≤ K^2 ∧
  P.real {ω | K < S h 0 t ω + S (-h) 0 t ω - 2*(t:ℝ)*v} ≤ η

/-- L:power-path-test in physical units, only its curvature conclusion. -/
def PhysicalPathTest.{w} (α : unitInterval) : Prop :=
  ∃ η A : ℝ, 0 < η ∧ 0 < A ∧
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      let v := velocity P N (marks ∘ M)
      let d := Real.sqrt (α:ℝ)
      ∀ (t : Time) (h K : ℝ), 1 ≤ (α:ℝ)*t → 0 < d*h → d*h ≤ 1 → 1 ≤ d*K →
        directionTests P N M (v 0) t η h K → (t:ℝ) * kappa v (h/4) ≤ A*K

/-- The velocity identifies the same physical speed on every realization.
The interval penalty and the flat score tail have uniform constants. -/
def DirectionBounds.{w} (α : unitInterval) (v : ℝ → ℝ) (B : ℝ → ℝ) : Prop :=
  ∃ t₀ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      velocity P N (marks ∘ M) = v ∧ IntervalPenalty P N M (v 0) B t₀ C c ∧
      ∀ t : Time, t₀ ≤ (t:ℝ) → ∀ s : Time, s ≤ t → ∀ z : ℝ, 1 ≤ z →
        P.real {ω | z * B t < |scoreFromZero N (marks ∘ M) .output 0 0 s ω - (s:ℝ)*v 0|}
          ≤ C * Real.exp (-(c*z))

/-- The upstream form avoids the later scale ratios of E:tt-R. -/
def ConditionalDirections.{w} : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → ∀ (S : Scales) (v : ℝ → ℝ),
    (∀ t, 0 < t → t * kappa v (1/S.B t) = S.B t) → Tendsto S.B atTop atTop →
    PhysicalPathTest.{w} α → DirectionBounds.{w} α v S.B →
    Ring.Join.Directions.{w} α (v 0) S.B

/-- Specialization for consumers that already have the later scale ratios. -/
def PhysicalDirections.{w} : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → ∀ (S : Scales) (v : ℝ → ℝ), S.Physical v →
    PhysicalPathTest.{w} α → DirectionBounds.{w} α v S.B →
    Ring.Join.Directions.{w} α (v 0) S.B

end TetrominoDeposition.Cell

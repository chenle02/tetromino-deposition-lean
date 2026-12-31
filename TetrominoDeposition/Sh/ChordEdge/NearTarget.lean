/-
Le Chen. T:sh-order, P:sh-chord U2, unit B3. A tilted winner close to the right edge.
Statement only. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.JoiningTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.ChordEdge

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω]

/-- E:sh-chord-13 at one normalized duration r, scale M and tolerance ε.
The start is y+D. The integer reward Q excludes the tilt term.
The two second moments are about the flat score and r, respectively. -/
def NearAt (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (v M r ε : ℝ) (χ : Counts × Marks → ℤ × ℤ) : Prop :=
  Measurable χ ∧ ∀ y : ℤ,
    let t := chordTime μ r
    let Z := readChoice χ t y N B
    let D := fun ω => ((Z ω).1 : ℝ)
    let Q := fun ω => ((Z ω).2 : ℝ)
    let F := chordScore μ N B r 0 y
    (∀ᵐ ω ∂P, Cell.passage (N ω) (B ω) 0 t (y + (Z ω).1) y = ↑(Z ω).2 ∧
      Q ω + (M/r)*D ω = chordScore μ N B r (M/r) y ω) ∧
    Integrable Q P ∧ Integrable D P ∧
    Integrable (fun ω => (F ω - Q ω)^2) P ∧ Integrable (fun ω => (D ω - r)^2) P ∧
    r*v - (∫ ω, Q ω ∂P) ∈ Icc 0 (ε*M) ∧
    (∫ ω, (F ω - Q ω)^2 ∂P) ≤ (ε*M)^2 ∧
    (∫ ω, (D ω - r)^2 ∂P) ≤ (ε*r)^2

/-- **B3.** Choose a family of tie rules, indexed by r,T, before the tolerance.
The large-r threshold is uniform over the horizon T ≥ r and every output. -/
def NearWinner.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
      let g := chordSpeed μ P N B
      IsChordSlope g 1 → (∃ p < 1, IsChordSlope g p) →
        ∃ χ : ℝ → ℝ → Counts × Marks → ℤ × ℤ,
          ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T →
            NearAt μ P N B (g 0) (scale μ P N B (g 0) T r) r ε (χ r T)

end TetrominoDeposition.Sh.ChordEdge

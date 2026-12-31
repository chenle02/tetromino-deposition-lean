/-
Le Chen. T:sh-order, P:sh-chord U2, unit B2. Two choices and joining. Statement only. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.BoxesTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.ChordEdge

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω]

/-- E:sh-chord-11 for either order of the two outputs. The path to y starts
at x, the flat winner to 0 starts at z. Ties are allowed. -/
def ExchangeFlat : Prop :=
  ∀ (n : Counts) (b : Marks), good n →
    ∀ (t : Time) (x y z q p : ℤ), (0 ≤ y ∧ x ≤ z) ∨ (y ≤ 0 ∧ z ≤ x) →
      Cell.passage n b 0 t x y = ↑q → Cell.passage n b 0 t z 0 = ↑p →
      (p : ℝ) = Cell.lineScore n b 0 (Cell.initialWindow t) .output 0 →
        ∃ a : ℤ, Cell.passage n b 0 t x 0 = ↑a ∧
          (q : ℝ) + p - Cell.lineScore n b y (Cell.initialWindow t) .output 0 ≤ a

/-- A fixed tie rule reads only the stopped record in coordinates centred at
the output. The first component is displacement and the second is ordinary reward. -/
def readChoice (χ : Counts × Marks → ℤ × ℤ) (t : Time) (y : ℤ)
    (N : Ω → Counts) (B : Ω → Marks) (ω : Ω) : ℤ × ℤ :=
  χ (stopped (shift y (N ω)) (shiftMarks y (B ω)) t)

/-- Moment and drift constraints on one choice. The cost is the positive
shortfall below rv. Both the rule and the bounds apply at all translated outputs. -/
def Choice (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (v M r C : ℝ) (drift : ℝ → Prop) : Prop :=
  ∃ χ : Counts × Marks → ℤ × ℤ, Measurable χ ∧ ∀ y : ℤ,
    let t := chordTime μ r
    let Z := readChoice χ t y N B
    let D := fun ω => ((Z ω).1 : ℝ)
    let S := fun ω => max (r*v - (Z ω).2) 0
    (∀ᵐ ω ∂P, Cell.passage (N ω) (B ω) 0 t (y + (Z ω).1) y = ↑(Z ω).2) ∧
    Integrable D P ∧ Integrable (fun ω => (D ω)^2) P ∧ Integrable S P ∧
    drift (∫ ω, D ω ∂P) ∧ (∫ ω, (D ω)^2 ∂P) ≤ C*r^2 ∧ (∫ ω, S ω ∂P) ≤ C*M

/-- The two mean displacements use the same d and a common bound C. -/
def TwoChoices (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (v d : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T →
    let M := scale μ P N B v T r
    Choice μ P N B v M r C (fun a => a ≤ (1-d)*r) ∧
    Choice μ P N B v M r C (fun a => (1-d/4)*r ≤ a)

/-- E:sh-chord-12. The estimate holds separately at each prescribed integer
start near the moving centre. It is uniform in that start and the horizon. -/
def Join (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (v d : ℝ) : Prop :=
  let c := 1-d/2
  let δ := d/16
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T → ∀ x : ℤ, |(x:ℝ)-c*r| ≤ δ*r/12 →
      AtLeast P (1-η) fun ω => ∃ q : ℤ,
        Cell.passage (N ω) (B ω) 0 (chordTime μ r) x 0 = ↑q ∧
        r*v - C*scale μ P N B v T r ≤ q

/-- **B2.** A second support strictly below 1 supplies the slower choice.
The same d determines the two drifts, the centre and the radius. -/
def ChoicesAndJoin.{w} : Prop :=
  ExchangeFlat ∧
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
      let g := chordSpeed μ P N B
      IsChordSlope g 1 → (∃ p < 1, IsChordSlope g p) →
        ∃ d : ℝ, 0 < d ∧ d < 1 ∧ TwoChoices μ P N B (g 0) d ∧ Join μ P N B (g 0) d

end TetrominoDeposition.Sh.ChordEdge

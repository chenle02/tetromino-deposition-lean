/-
Le Chen. P:sh-chord. Book, Chapter 20. The line score and speed use normalized time as in
Sh.ChordTarget.
-/
module

public import TetrominoDeposition.Sh.ChordTarget

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Speed

open Graphical

/-- E:sh-chord-5. Both bounds hold at every real tilt. -/
def Growth.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
      let g := chordSpeed μ P N B
      let D := 96 * Real.exp 1 / chordClock μ
      0 ≤ g 0 ∧ g 0 ≤ D ∧ ∀ u : ℝ, |u| - D ≤ g u ∧ g u ≤ g 0 + |u|

/-- K2a. K1 supplies both mean reaches. The shape is the U1 clause of CommonChord. -/
def SpeedFromReach.{w} : Prop :=
  ChordReachLaw.{w} → ChordSpeedShape.{w} ∧ Growth.{w}

/-- K2b. E:sh-chord-6 for every output, with a common pair of constants on each
bounded tilt interval. The tail is centred at the mean of the finite-time score. -/
def Comparison.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ U : ℝ, 0 ≤ U → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
    ∀ s : ℝ, 0 ≤ s → ∀ u : ℝ, |u| ≤ U → ∀ y : ℤ,
      let X := chordScore μ N B s u y
      let m := ∫ ω, X ω ∂P
      Integrable X P ∧
      0 ≤ s * chordSpeed μ P N B u - m ∧
      s * chordSpeed μ P N B u - m ≤ C * Real.sqrt ((1 + s) * Real.log (2 + s)) ∧
      ∀ x : ℝ, 0 ≤ x → P.real {ω | x ≤ |X ω - m|} ≤
        C * Real.exp (-(c * min (x ^ 2 / (1 + s)) x))

end TetrominoDeposition.Sh.Speed

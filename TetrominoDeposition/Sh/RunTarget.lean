/-
Le Chen. P:sh-chord, one strict chord, step 2, second part: joining two prescribed sites at a
speed below the reach, for the marks of a jar. Statement only. Book, Chapter 20, for
L:power-prescribed (Chapter 14). For the single cell: `Cell.VelocityRun`. Physical units.
-/
module

public import TetrominoDeposition.Sh.ChordTarget
public import TetrominoDeposition.Cell.VelocityRunTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link

open Graphical Cell Cell.Chord

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Failure to reach y from x over (0,t] with at least c reward, including no route at all. -/
def markMissed (N : Ω → Counts) (B : Ω → Marks) (t : Time) (x y : ℤ) (c : ℝ) : Set Ω :=
  {ω | ¬ ∃ k ∈ weightsAt (N ω) (B ω) 0 t x y, c ≤ (k:ℝ)}

/-- **Step 2, second part.** `Cell.VelocityRun` for any marks with interacting mass. The rate α
is replaced by λ. The depth D of the speed enters the margin at the ends of [-V,V]. The tilt is
not centred here, and the speed need not be even. -/
def MarkRun.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
      let v := velocity P N B
      let l := chordClock μ
      ∀ D b V q : ℝ, 0 ≤ D → (∀ u : ℝ, l*|u| - D ≤ v u) → 0 < b → b < l → 1 < V →
        v 0 + D ≤ ((l-b)/2)*(V-1) → 8 ≤ q →
        ∀ᶠ T : ℝ in atTop, ∀ t : Time,
          T^((42:ℝ)/100) ≤ (t:ℝ) → (t:ℝ) ≤ T^((801:ℝ)/1000) →
          ∀ x y : ℤ, |(x:ℝ)-y| ≤ b*t →
            let F := markMissed N B t x y (bestValue v V t ((x:ℝ)-y) - T^((43:ℝ)/100))
            NullMeasurableSet F P ∧ P.real F ≤ T^(-10*q)

end TetrominoDeposition.Sh.Link

/-
Le Chen. T:line-variance (c), statement only. L:jar-meeting and E:jar-meeting, Book,
Chapter 13.
-/
module

public import TetrominoDeposition.EveryJar.AncestryTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.EveryJar

open Graphical

/-- One absolute constant for all joint jar laws. The flat height and
the leftmost maximizing ancestors are read after launches at t.
The deterministic closed interval has full length B. -/
def JarMeeting.{u} : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (μ : Measure Mark) [IsProbabilityMeasure μ]
      (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Marks), Inputs μ P N M →
    ∀ t : Time, 2 ≤ (t : ℝ) → ∀ d : ℕ, 1 ≤ d → ∀ a B η : ℝ, 0 ≤ B →
      P.real {ω | (jarValue (N ω) (M ω) true t 0 : ℝ) ∉ Icc a (a+B)} ≤ η →
      P.real {ω | jarAncestor (N ω) (M ω) true t 0 ≠ jarAncestor (N ω) (M ω) true t d} ≤
        C * (η + (d : ℝ) * (1+B)^2 / (t : ℝ))

end TetrominoDeposition.EveryJar

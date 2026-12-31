/-
Le Chen. L:goe-adjoint, part 1, for the reference field of T:goe-flat. One layer of the
exponential model on a stationary row, and its inverse in law. Statement only. Book, Chapter
18.
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Goe.ExpLayer

/-! ### One layer -/

/-- The increment of a row between the sites i and i + 1. -/
def diff (W : ℤ → ℝ) (i : ℤ) : ℝ := W (i + 1) - W i

/-- The next row. Its site i stands for the site i + 1/2 of the book. -/
def up (W E : ℤ → ℝ) (i : ℤ) : ℝ := max (W i) (W (i + 1)) + E i

/-- The reverse weight of the layer at the site i of the old row. -/
def back (W E : ℤ → ℝ) (i : ℤ) : ℝ := min (up W E i) (up W E (i - 1)) - W i

/-- The old row computed from the next row F and reverse weights G. -/
def down (F G : ℤ → ℝ) (i : ℤ) : ℝ := min (F i) (F (i - 1)) - G i

/-- The forward weights computed from the next row F and reverse weights G. -/
def fore (F G : ℤ → ℝ) (i : ℤ) : ℝ := F i - max (down F G i) (down F G (i + 1))

/-! ### Laws -/

/-- The law of U - V for independent exponentials U and V of rates ρ and 1 - ρ. -/
def stepLaw (ρ : ℝ) : Measure ℝ :=
  ((expMeasure ρ).prod (expMeasure (1 - ρ))).map fun p => p.1 - p.2

/-- The entries of X have law μ, the entries of Y have law ν, and all of them together are
independent. -/
structure TwoRows {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (μ ν : Measure ℝ)
    (X Y : Ω → ℤ → ℝ) : Prop where
  first : ∀ i, HasLaw (fun ω => X ω i) μ P
  second : ∀ i, HasLaw (fun ω => Y ω i) ν P
  independent : iIndepFun (fun (s : ℤ ⊕ ℤ) ω => Sum.elim (X ω) (Y ω) s) P

/-! ### Targets -/

/-- The difference and the minimum of the two exponentials are independent, and the minimum is
exponential of rate one. -/
def ExpSplitTarget : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    ((expMeasure ρ).prod (expMeasure (1 - ρ))).map (fun p => (p.1 - p.2, min p.1 p.2)) =
      (stepLaw ρ).prod (expMeasure 1)

/-- One layer with fresh weights on a stationary row. The two edge differences at the sites are
independent exponentials of rates ρ and 1 - ρ, and the next row is stationary with reverse
weights independent of all its increments. -/
def RowRegroupTarget : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W E : Ω → ℤ → ℝ),
      TwoRows P (stepLaw ρ) (expMeasure 1) (fun ω => diff (W ω)) E →
        TwoRows P (expMeasure ρ) (expMeasure (1 - ρ))
          (fun ω i => up (W ω) (E ω) i - W ω i) (fun ω i => up (W ω) (E ω) i - W ω (i + 1)) ∧
        TwoRows P (stepLaw ρ) (expMeasure 1)
          (fun ω => diff (up (W ω) (E ω))) (fun ω => back (W ω) (E ω))

/-- The layer has an exact inverse, on every pair of rows. A constant added to the old row is
added to the next row and leaves the reverse weights unchanged. -/
def RowInverseTarget : Prop :=
  (∀ W E : ℤ → ℝ, down (up W E) (back W E) = W ∧ fore (up W E) (back W E) = E) ∧
  (∀ F G : ℤ → ℝ, up (down F G) (fore F G) = F ∧ back (down F G) (fore F G) = G) ∧
  ∀ (W E : ℤ → ℝ) (c : ℝ), up (fun i => W i + c) E = (fun i => up W E i + c) ∧
    back (fun i => W i + c) E = back W E

end TetrominoDeposition.Goe.ExpLayer

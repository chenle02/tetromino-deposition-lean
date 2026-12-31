/-
Le Chen. The law of X_GOE in T:goe-flat, statement only: the Tracy-Widom distribution function
F₁ as a Fredholm series in the Airy function, and the probability law on the line with this
distribution function. Book, Chapter 1.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Goe

/-- The Airy function Ai on the real line, by its power series at zero. -/
def airyAi (x : ℝ) : ℝ :=
  (3 : ℝ) ^ (-(2 / 3) : ℝ) *
      ∑' k : ℕ, x ^ (3 * k) / (9 ^ k * (k.factorial : ℝ) * Real.Gamma (k + 2 / 3)) -
    (3 : ℝ) ^ (-(4 / 3) : ℝ) *
      ∑' k : ℕ, x ^ (3 * k + 1) / (9 ^ k * (k.factorial : ℝ) * Real.Gamma (k + 4 / 3))

/-- The n-fold integral of the minors of the kernel Ai(x + y + s) over (0,∞)ⁿ. -/
def airyMinors (s : ℝ) (n : ℕ) : ℝ :=
  ∫ x : Fin n → ℝ, (Matrix.of fun i j => airyAi (x i + x j + s)).det
    ∂(Measure.pi fun _ => volume.restrict (Ioi (0 : ℝ)))

/-- F₁(s), the Fredholm determinant of 1 - Ai(x + y + s) on L²(0,∞), as a series. -/
def goeCdf (s : ℝ) : ℝ := ∑' n : ℕ, (-1) ^ n / (n.factorial : ℝ) * airyMinors s n

/-- ρ is the law of X_GOE: its distribution function is F₁. -/
def IsGoeLaw (ρ : Measure ℝ) : Prop := ∀ s : ℝ, ρ.real (Iic s) = goeCdf s

/-- The law of X_GOE exists. Statement only. `Goe.flatLawAndVariance` contains it. -/
def GoeLawExists : Prop := ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ IsGoeLaw ρ

end TetrominoDeposition.Goe

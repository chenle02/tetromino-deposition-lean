/-
Le Chen. The conclusion of P:mix-u-x and P:mix-c5 that L:mix-mixed uses (unit D12 of plan
(c)), statement only: the three estimates E:mix-39 for the price and meeting weights of two
experiments, with constants common to all fractions 0 < α ≤ 1. Book, Chapter 19 (E:mix-u-x-X,
E:mix-39).
-/
module

public import TetrominoDeposition.Mix.CutWitnessTarget
public import TetrominoDeposition.Mix.DisplacementTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Exchange (GoodSetP)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The physical horizon of the sticky duration n^(1+ζ). -/
def stickyHor (ζ : ℝ) (n : ℕ) : ℝ := (n:ℝ) ^ (1 + ζ) / X.α

/-- The price weight x in sticky units: α times the expected integral of the physical prices over
the cuts, for the family `stickyFamily` of unit D2. The offers of l are physical: a sticky offer f
is f / d there. -/
def priceTotal (hor : ℕ → ℝ) (good : Set S) (n : ℕ) (l : Ordered.Offers) : ℝ :=
  X.α * ∫ o, ∫ ω, ((stickyFamily X hor good).sample n l).price o ω ∂X.law
    ∂(stickyFamily X hor good).ν n

/-- The meeting weight y, the same in both units. It is the probability of a meeting. -/
def meetTotal (hor : ℕ → ℝ) (good : Set S) (n : ℕ) (l : Ordered.Offers) : ℝ :=
  ∫ o, ∫ ω, ((stickyFamily X hor good).sample n l).meeting o ω ∂X.law
    ∂(stickyFamily X hor good).ν n

end OneDiagram

/-- **E:mix-39** (E:mix-u-x-X) with one set of constants. At the integer age n with the scale A,
take two experiments of sticky duration n^(1+ζ). Each has a finite list of starts with any real
offers, a singleton to its right, and one start or the singleton at zero. `Offers.allowed` says that
every start is at a distance between n^(-a) A²/4 and 4 n^a A² from the singleton. Then the weights
satisfy the three bounds. The exponents, constants and first age precede the space, the fraction,
the age and the offers. -/
def UniformWeights.{v} : Prop :=
  ∃ (ζ a e b Ce Cl Cm : ℝ) (n₀ : ℕ), 0 < ζ ∧ 0 < a ∧ 0 < e ∧ 0 < b ∧ 0 < Ce ∧ 0 < Cl ∧ 0 < Cm ∧
    1 ≤ n₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (good : Set S),
      GoodSetP X.law X.N X.B (stickyHor X ζ) good →
      ∀ (n : ℕ) (A : ℝ), n₀ ≤ n → IsScale X n A →
      ∀ l h : Ordered.Offers, l.allowed n (A ^ 2) a → h.allowed n (A ^ 2) a →
        let x := priceTotal X (stickyHor X ζ) good n
        let y := meetTotal X (stickyHor X ζ) good n
        |x l * y h - y l * x h| ≤ Ce * (n:ℝ) ^ (-e) ∧
          y l ≤ 1 ∧ 1 - y l ≤ Cl * (n:ℝ) ^ (-b) ∧ x l ≤ Cm * (n:ℝ) ^ (b / 2)

end TetrominoDeposition.Mix

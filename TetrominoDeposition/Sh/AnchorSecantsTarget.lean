/-
Le Chen. T:sh-order. Slope decay, speed increment and separated secants for the
square, S3 of P:sh-scales. Book, Chapter 20, proof. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorScalesTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh

open Graphical

universe u

/-- E:sh-scales-4 for each sufficiently small fixed cap. The power bound
applies to the slope of any Q4 envelope with this cap and these data. -/
def AnchorPower (g : ℝ → ℝ) (L : Time → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ h₀ ∈ Ioc 0 δ,
    (∃ B h : Time → ℝ, AnchorEnvelope g L B h h₀) ∧
    ∃ σ q C c : ℝ, 0 < σ ∧ 1 < q ∧ 0 < C ∧ 0 < c ∧
      (∀ B h : Time → ℝ, AnchorEnvelope g L B h h₀ →
        ∀ t : Time, 1 ≤ t → h t ≤ C * (t : ℝ) ^ (-σ)) ∧
      ∀ b : ℝ, |b| ≤ h₀ → c * |b| ^ q ≤ g b - g 0

/-- E:sh-scales-5. For each b the same two sequences serve every index.
The endpoints are consecutive terms of u and the interior point is d j. -/
def AnchorSecantGaps (g : ℝ → ℝ) : Prop :=
  ∃ P c : ℝ, 1 ≤ P ∧ 0 < c ∧ ∀ b ∈ Ioc (0 : ℝ) 1,
    ∃ u d : ℕ → ℝ, ∀ j : ℕ,
      let x := u (j + 1)
      let y := d j
      let z := u j
      let κ := fun r : ℝ => g r - g 0
      let left := (κ y - κ x) / (y - x)
      let right := (κ z - κ y) / (z - y)
      0 < x ∧ x < y ∧ y < z ∧ z ≤ b / 2 ∧
        c * b ^ P * (2 : ℝ) ^ (-(P * j)) ≤ min (y - x) (z - y) * (right - left)

/-- **S3 of P:sh-scales.** Both clauses use the same speed in anchor units.
The deviations are those of the flat score from its finite-time mean. -/
def AnchorSecants : Prop :=
  ∃ (g : ℝ → ℝ) (L : Time → ℝ),
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      anchorSpeed P N = g ∧ ∀ t : Time, anchorMad P N t 0 = L t) ∧
    AnchorPower g L ∧ AnchorSecantGaps g

end TetrominoDeposition.Sh

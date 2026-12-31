/-
Le Chen. L:full-gain, the two exceptional families. Book, Chapter 7. Statement only.
-/
module

public import TetrominoDeposition.Ring.RateTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.FiniteRing

open Graphical TetrominoDeposition.Ring

/-- Height of the piece in its chosen orientation. -/
def pieceHeight (g : Mark) : ℕ := 1 + (piece g.1).sup Prod.snd

/-- T − B modulo L, using cells on the actual top and bottom rows. -/
def differences (L : ℕ) (g : Mark) : Set (ZMod L) :=
  {b | ∃ j k : ℤ, (j, pieceHeight g - 1) ∈ piece g.1 ∧ (k, 0) ∈ piece g.1 ∧
    ((j - k : ℤ) : ZMod L) = b}

/-- Shape 10 is the square and shape 0 is the horizontal four-cell bar. -/
def ExceptionalShape (L : ℕ) (p : Shape) : Prop :=
  (p = 10 ∧ L = 3) ∨ (p = 0 ∧ 5 ≤ L ∧ L ≤ 7)

/-- The rule may vary from launch to launch. -/
def OnlyShape (μ : Measure Mark) (p : Shape) : Prop :=
  ∀ g : Mark, μ {g} ≠ 0 → g.1 = p

def ExceptionalJar (L : ℕ) (μ : Measure Mark) : Prop :=
  ∃ p : Shape, ExceptionalShape L p ∧ OnlyShape μ p

/-- The rate in E:height-rate, per launch from the flat start. -/
def HasVarianceRate.{u} (L : ℕ) [NeZero L] (μ : Measure Mark) (σ₂ : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Stream L), IID P (letterLaw L μ) Z →
      Tendsto (fun n : ℕ => variance (originColumn Z n) P / (n : ℝ)) atTop (𝓝 σ₂)

/-- L:full-gain. The two launches act in chronological order on any real
profile. E:zero-rate includes the limit of the unscaled variance. -/
def FullGain.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L], 3 ≤ L →
    (∀ g : Mark, Landing.width g < L →
      (∀ b : ZMod L, b ∉ differences L g → ∀ f : Surface L,
        peak (run [(0, g), (b, g)] f) ≤ peak f + 2 * (pieceHeight g : ℝ) - 1) ∧
      (differences L g = Set.univ ↔ ExceptionalShape L g.1)) ∧
    ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
      ∀ p : Shape, ExceptionalShape L p → OnlyShape μ p →
        let h : ℝ := pieceHeight (p, false)
        let w : ℝ := Landing.width (p, false)
        launchSpeed L μ = h ∧ HasVarianceRate.{u} L μ 0 ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (Z : Ω → Stream L), IID P (letterLaw L μ) Z →
            Tendsto (fun n : ℕ => variance (originColumn Z n) P) atTop
              (𝓝 (h ^ 2 * (1 - w / L) / (w / L) ^ 2))

end TetrominoDeposition.FiniteRing

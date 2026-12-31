/-
Le Chen. T:sh-order. The flat estimate in P:sh-mixed. Book, Chapter 20, E:sh-mixed-3.
Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorMixedTarget
public import TetrominoDeposition.Sh.AnchorInverseTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.Sh

open Graphical

universe u

namespace FlatComparison

/-- The speed of the supported square for every realization of the clocks. -/
def Speed (g : ℝ → ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → anchorSpeed P N = g

/-- The real duration with width m. We only use this at sufficiently large m. -/
def duration (g : ℝ → ℝ) (m : ℕ) : ℝ :=
  √(m : ℝ) / (g (1 / √(m : ℝ)) - g 0)

/-- E:sh-mixed-3 at the given exponents. The gap d rounds up to a site.
The horizon T stays real. Both factors use the same flat anchors. -/
def Estimate (g b : ℝ → ℝ) (a ζ σx : ℝ) : Prop :=
  ∃ (C : ℝ) (m₀ : ℕ), 0 < C ∧ 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
    let s := duration g m
    let n := ⌈s⌉₊
    let d := ⌈(m : ℝ) * (n : ℝ) ^ (-a)⌉₊
    let T := ((n : ℝ) ^ (1 + ζ)).toNNReal
    1 ≤ s ∧ b s ^ 2 = m ∧ (m : ℝ) ≤ b n ^ 2 ∧ b n ^ 2 ≤ 2 * m ∧ (m : ℝ) ≤ C * n ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      let F := fun ω i => anchorScore N T 0 i ω
      ∀ k : ℕ, 1 ≤ k → k ≤ m → ∀ (A : Finset ℤ) (hA : A.Nonempty),
        A ⊆ Finset.Icc (-(m : ℤ)) 0 → ∀ f : ℤ → ℝ, A.sup' hA f = 0 →
          let X := fun ω => (Gaussian.offered A hA f (F ω) - F ω 0) * (F ω k - F ω 0)
          Integrable X P ∧
          |∫ ω, X ω ∂P| ≤ C * m * ((n : ℝ) ^ (-σx) + √((d : ℝ) / m))

end FlatComparison

/-- The common exponents precede the size, clock space, displacement,
nonempty list of sites and normalized real offers. -/
def AnchorFlatMixed : Prop :=
  ∀ g b : ℝ → ℝ, FlatComparison.Speed.{u} g → AnchorInverse g b →
    ∃ a ζ σx : ℝ, 0 < a ∧ 0 < ζ ∧ ζ < 1 / 2 ∧ 0 < σx ∧
      FlatComparison.Estimate.{u} g b a ζ σx

end TetrominoDeposition.Sh

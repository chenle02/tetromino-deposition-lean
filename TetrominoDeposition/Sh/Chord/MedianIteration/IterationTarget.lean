/-
Le Chen. P:sh-chord A4. The median tail bound for a jar, in physical time. Book, Chapters 14
and 20. Statement only, following Cell.StripIteration.
-/
module

public import TetrominoDeposition.Sh.RangesTarget
public import TetrominoDeposition.Cell.StripIterationTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link

open Graphical Cell Cell.Chord

/-- E:power-median at every positive threshold. For fixed jar, centre and
margin parameters, both cutoffs precede the choice of marked clocks.
The physical tilt is m₀ + u and m is any median of the output score. -/
def MarkStripIteration.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ m₀ a κ c : ℝ, 0 < a → 0 < c → κ < chordClock μ →
      ∀ᶠ H : ℕ in atTop,
        let A := base H
        let q := momentOrder H
        ∀ᶠ X : ℝ in atTop, ∀ T : Time, (T:ℝ) = X →
          ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts) (J : Ω → Marks), Inputs μ P N J →
            let g := centred (velocity P N J) m₀
            Margin g a κ c →
            ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
              let h := powers H K ζ
              K ∈ markUsable P N J m₀ h a q →
              ∀ u : ℝ, |u| < a → heightScale h g a u T 1 ≤ (T:ℝ)^((1:ℝ)/2+h.δ) →
                let F := scoreFromZero N J .output (m₀+u) 0 T
                ∀ m : ℝ, isMedian P F m → ∀ x : ℝ, 0 < x →
                  x*(P.real {ω | x < |F ω-m|})^(1/q)/envelope h g a u T x ≤ A⁻¹

end TetrominoDeposition.Sh.Link

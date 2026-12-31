/-
Le Chen. Sites and prescribed paths for the fresh extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.PrescribedTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- The grid is deterministic. Its spacing is set by the width at the
shorter duration s. The probability concerns fresh clocks only. -/
def ExtensionGrid.{v} : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ᶠ H : ℕ in atTop,
      let q := momentOrder H
      ∀ α : unitInterval, 0 < (α:ℝ) →
        ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
          let g := velocity P N (marks ∘ M)
          ∀ a c : ℝ, 0 < a → 0 < c → leftRate g a < (α:ℝ) →
            (∀ d ∈ Ioc (0:ℝ) 1, leftRate g a+c*d^2 ≤ leftRate g (a+d)) →
            ∀ᶠ X : ℝ in atTop, ∀ T s : Time, (T:ℝ) = X → (s:ℝ) = η*X →
              ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
                let h := powers H K ζ
                K ∈ usable P N M h a q →
                ∀ u ν : ℝ, Relevant h g a u T 1 → (∀ w, g u+ν*(w-u) ≤ g w) →
                  let S := heightScale h g a u s 1
                  let W := widthScale h g a u
                  ∃ z : ℤ, let y := fun j : ℤ => z+j*⌈W s 1/4⌉
                    ∀ x : ℤ, ∃ i : ℤ,
                      |(i:ℝ)| ≤ (8/η)*(1+|(x:ℝ)-ν*T|/W T 1) ∧
                      tiltLoss g a s ((x:ℝ)-y i) u ≤ S ∧
                      ∀ k : ℝ, 1 ≤ k → k ≤ X^((3:ℝ)/1000) →
                        let D := joinFailure N M 0 s x (y i)
                          (bestValue g a s ((x:ℝ)-y i) - 54*(k*S))
                        NullMeasurableSet D P ∧
                          P.real D ≤ 4000*(1026000*k^(-1+h.ε))^q + X^(-10*q)

end TetrominoDeposition.Cell

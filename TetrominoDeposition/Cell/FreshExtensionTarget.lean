/-
Le Chen. The gain comparison on a fresh extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ExtensionGridTarget
public import TetrominoDeposition.Cell.ClockFilm

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- Integrate over the fresh film with the original film held fixed.
The same integrable error works at every junction site. -/
def FreshExtension : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (ρ : Measure Film) [IsProbabilityMeasure ρ], MarkedClocks α ρ frames flags →
      let g := velocity ρ frames (marks ∘ flags)
      ∀ a c : ℝ, 0 < a → 0 < c → leftRate g a < (α:ℝ) →
        (∀ d ∈ Ioc (0:ℝ) 1, leftRate g a+c*d^2 ≤ leftRate g (a+d)) →
        ∃ C : ℝ, 1 ≤ C ∧ ∀ η θ : ℝ, 0 < η → η ≤ 1 → 0 < θ →
          ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
            let A := base H
            ∀ᶠ X : ℝ in atTop, ∀ T d s : Time, (T:ℝ) = X →
              d+s = T → (s:ℝ) = η*X →
              ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
                let h := powers H K ζ
                K ∈ usable ρ frames flags h a (momentOrder H) →
                ∀ u ν : ℝ, Relevant h g a u T 1 → (∀ w, g u+ν*(w-u) ≤ g w) →
                  let S := fun t : Time => heightScale h g a u t 1
                  let W := widthScale h g a u T 1
                  let F := scoreFromZero frames (marks ∘ flags) .output u
                  let m := ∫ f, F 0 T f ∂ρ
                  ∃ V : Film → ℝ, Integrable V ρ ∧
                    (∫ f, V f ∂ρ) ≤ D * (A⁻¹)^4 * S T ∧
                    ∀ᵐ f ∂ρ, 0 ≤ V f ∧ ∀ x : ℤ,
                      (1-X^(-3:ℝ))*(F x d f + (s:ℝ)*g u) ≤
                        m + C*S s + θ*S T*(1+|(x:ℝ)-ν*T|/W) + V f

end TetrominoDeposition.Cell

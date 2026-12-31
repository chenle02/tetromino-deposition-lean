/-
Le Chen. Common choices and energies for the median recursion. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripDivisionTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- At one failed median test choose the side, level and mass once.
The last partition has no children. Its upper bound uses fresh changes.
The constants precede H, and the time cutoff precedes K and ζ. -/
def StripChoices : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (ρ : Measure Film) [IsProbabilityMeasure ρ], MarkedClocks α ρ frames flags →
      let v := velocity ρ frames (marks ∘ flags)
      ∀ a c : ℝ, 0 < a → 0 < c → leftRate v a < (α:ℝ) →
        (∀ d ∈ Ioc (0:ℝ) 1, leftRate v a+c*d^2 ≤ leftRate v (a+d)) →
        ∃ D C : ℝ, 1 ≤ D ∧ 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
          let A := base H
          let q := momentOrder H
          let N := 100*H
          let j := fun d : ℕ => (2^H:ℕ)^(200+2000*d)
          ∀ᶠ X : ℝ in atTop, ∀ T : Time, (T:ℝ) = X →
            ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
            let h := powers H K ζ
            K ∈ usable ρ frames flags h a q →
            ∀ u : ℝ, |u| < a → heightScale h v a u T 1 ≤ (T:ℝ)^((1:ℝ)/2+h.δ) →
              let F := recordScore T u ∘ tape
              let B := envelope h v a u T
              ∀ m : ℝ, isMedian ρ F m →
                (∃ x : ℝ, 0 < x ∧ A⁻¹ < x*(ρ.real {f | x < |F f-m|})^(1/q)/B x) →
                ∃ (b : Bool) (z r : ℝ),
                  let π := r^(-q)
                  let S := heightScale h v a u T r
                  let G := rampTail b m z q ∘ recordScore T u
                  let s := fun d => T / (j d : Time)
                  let E := fun d => pieceEnergy ρ tape G (s d) (j d)
                  Relevant h v a u T r ∧ 0 < S ∧ 0 < π ∧
                  rampLevel ρ F B b m z q r A D S ∧ rampMoment ρ (G ∘ tape) z q π D S ∧
                  variance (G ∘ tape) ρ ≤ E 0 ∧
                  E N ≤ 4*D*A^4*π*S^2 ∧
                  ∀ d < N,
                    let J := childEnergy ρ tape G (s d) (s (d+1)) (j d) ((2^H:ℕ)^2000)
                    2*E d ≤ E (d+1)+J ∧ J ≤ C*A^(-(10:ℝ))*π*S^2

end TetrominoDeposition.Cell

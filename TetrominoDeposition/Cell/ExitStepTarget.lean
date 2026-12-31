/-
Le Chen. Extending the slope interval and controlling one more tracking step. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.ChordGeometryTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- If the derivative at the new edge covers the velocity, no more
extension is necessary. The excess at the old edge bounds the cost. -/
def ExtendSlopes : Prop :=
  ∀ v : ℝ → ℝ, ConvexOn ℝ univ v → (∀ x, v (-x) = v x) →
    ∀ a d l X e : ℝ, 0 < a → 0 < d → 0 < l → 0 ≤ e →
      |X| ≤ Chord.leftRate v a*l+e →
      |X| ≤ Chord.leftRate v (a+d)*l →
      ∃ x ∈ Icc (-(a+d)) (a+d),
        (∀ y, Chord.objective v l X x ≤ Chord.objective v l X y) ∧
        ∀ V ≥ a+d, Chord.bestValue v a l X - d*e ≤ Chord.bestValue v V l X ∧
          Chord.bestValue v V l X = Chord.objective v l X x

/-- Conditional on one lower and at most three upper score tests,
keep the velocity inside a slightly larger interval and control the loss.
The test slopes are selected before the reward and displacement. -/
def SafeVelocityStep : Prop :=
  ∀ v : ℝ → ℝ, ConvexOn ℝ univ v → (∀ x y, |v x-v y| ≤ |x-y|) →
    ∀ V g b l X h θ r : ℝ, 1 < V → 0 < g → v 0 ≤ g*(V-1) →
      (∀ x, (b+g)*|x| ≤ v x) → b ≤ 1 → 4*θ ≤ b →
      0 < l → |X| ≤ b*l → 0 < h → 2*h ≤ l →
      0 < θ → θ ≤ 1/13 → 0 < r → r ≤ 1 → 12*θ*l*r ≤ h →
      ∃ y ∈ Icc (-V) V, ∃ U : Finset ℝ,
        U.card ≤ 3 ∧ (∀ u ∈ U, |u| ≤ V+1) ∧
        ∀ p Z : ℝ, θ*l*v y-θ*h ≤ p+y*Z →
          (∀ u ∈ U, p+u*Z ≤ θ*l*v u+θ*h) →
          let t := (1-θ)*l
          Chord.bestValue v V l X - h ≤ Chord.bestValue v V t (X-Z) + p ∧
          |X-Z| ≤ b*t + 12*θ*h/r

def ExitStep : Prop := ExtendSlopes ∧ SafeVelocityStep

end TetrominoDeposition.Cell

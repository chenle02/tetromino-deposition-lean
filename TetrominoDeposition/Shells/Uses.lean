/-
Le Chen. S6 obligation for disjoint used launches and free segment times. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Events

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells

open Cell (AxisZ)

/-- Both endpoints are free in time and layer, including zero duration.
Equality at the score threshold counts. -/
def Success (v a b r x : ℝ) (y : ℝ) (X : AxisZ) (p : History) : Prop :=
  p.Valid X none ∧ before a ≤ p.first ∧ p.last ≤ after b ∧
  p.Confined none (siteWindow y r) ∧ x ≤ p.centered v

def TwoUses (v a b r x : ℝ) (y z : ℝ) (X : AxisZ) : Prop :=
  ∃ p q, Success v a b r x y X p ∧ Success v a b r x z X q ∧ p.SeparateUses q

/-- S6 intermediate obligation. The two translates may overlap or
coincide. The bound uses the unshifted probability p(x) for all
pairs of integer translates of a real center. -/
def UseTransfer (μ : Measure AxisZ) (v : ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∀ (r x y : ℝ), 0 ≤ r → 0 < x →
    ∃ B, Reads (fun X => ∃ p, Success v a b r x y X p) B ∧
      ∀ i j : ℤ, ∃ A, Reads (TwoUses v a b r x (y + i) (y + j)) A ∧ μ A ≤ (μ B) ^ 2

end TetrominoDeposition.Shells

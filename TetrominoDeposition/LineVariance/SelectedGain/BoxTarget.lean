/-
Le Chen. T:line-variance. A common maximizing input and a bound on the sites reached
in the ordinary searches of large boxes. Book, Chapter 13. Statement only.
-/
module

public import TetrominoDeposition.LineVariance.AncestorGain.PriceTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter

namespace TetrominoDeposition.LineVariance.SelectedGain

open Graphical EveryJar

/-- On the line tie, both backward searches on the ordinary word reach
the selected common input at the maximum. All finite scores, including
those at sites reached by other optimal or nonoptimal paths, are local. -/
def BoxDetection : Prop :=
  ∀ T : Time, 2 ≤ T → ∀ d : ℤ, 1 ≤ d → (d : ℝ) ≤ T → ∀ (p : ℤ) (m : ℕ),
    ∀ n : Counts, good n → ∀ b : Marks,
      jarSlope n b T d = p → AncestorGain.meet n b T d → SelectedSpacing.goodLists n T m →
      ∀ᶠ q : ℕ in atTop,
        let W := jarOrdinary (jarBoxLaunches n b T q)
        let x := jarAncestor n b true T 0
        let M := jarTop d p W
        M = (lineHeight n b T 0 : ℤ) ∧
        jarSearch (jarPoint 0 0) W x = (M : WithBot ℤ) ∧
        jarSearch (jarPoint d p) W x = (M : WithBot ℤ) ∧
        ∀ y : ℤ, jarSearch (jarStart d p) W y ≠ ⊥ → |(y : ℝ)| ≤ 401 * (T : ℝ) + 4

/-- Only deterministic clauses of the clock and word inputs are used.
The result applies to every good history satisfying the three tests. -/
def DetectionFromSearch : Prop :=
  JarParentPaths → WordSearch → JarMaximum → JarWordLaw.{0} → JarWordGain → BoxDetection

end TetrominoDeposition.LineVariance.SelectedGain

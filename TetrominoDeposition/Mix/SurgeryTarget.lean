/-
Le Chen. Statement only: the change of clocks after one cut at one price,
in the form that the recursion for the time near a tie uses. Book, Chapter 19, the hypotheses
of L:mix-space as verified by L:mix-a19.
-/
module

public import TetrominoDeposition.Mix.PriceTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Ages

/-- Contact at the cut with r of sticky time left, and none at a cut with between 0 and r - R of
time left: the cut is within R of the last contact with the allowance h. -/
def lastTouches {S : Type*} [MeasurableSpace S] (X : Diagram S) (T r : ℝ) (m : ℕ) (a : ℤ)
    (h R : ℝ) : Set S :=
  {ω | ω ∈ touches X T r m a h ∧ ∀ u : ℝ, 0 < u → u < r - R → ω ∉ touches X T u m a h}

/-- One cut and one price. After a successful change of the clocks in a slab, the cut is among
the last contacts, within the length R, for one of the integer allowances j < J. The factor
A exp(A h^(1-η)) pays for the success and for the choices of slab and centre. The sum pays for
the failed tests at the dyadic radii 2^l, with the same price. R and J may depend on the diagram
and on h. All other constants come before the fraction. -/
def UniformTouchSurgery.{v} : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ om : ℝ, 0 < om → om < η/4 →
    ∃ A D c H Q : ℝ, 1 ≤ A ∧ 1 ≤ D ∧ 0 < c ∧ 1 ≤ H ∧ 0 ≤ Q ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), X.α ≤ T → ∀ m : ℕ, 1 ≤ m →
        ∀ h : ℝ, H ≤ h → ∃ (R : ℝ) (J : ℕ), 0 ≤ R ∧ R ≤ A * h^Q ∧ J ≤ A * h^Q ∧
          ∀ r : ℝ, R < r → r < T → ∀ a : ℤ,
            X.law (touches X T r m a h) ≤
              ENNReal.ofReal (A * Real.exp (A * h^(1-η))) *
                ∑ j ∈ Finset.range J, X.law (lastTouches X T r m a j R) +
              ENNReal.ofReal A * ∑' l : ℕ, (if h ≤ D * 2^l then
                ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ) * (1-om)))) *
                  X.law (touches X T r m a (D * 2^l)) else 0)

end TetrominoDeposition.Mix

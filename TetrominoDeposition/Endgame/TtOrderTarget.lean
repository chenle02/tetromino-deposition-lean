/-
Le Chen. Statement. T:tt-order at one fraction, from the conclusions of the
three suppliers T03, T04 and T05 on one reference clock space. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.ResponseOrderTarget
public import TetrominoDeposition.Endgame.CurvatureSupplyTarget
public import TetrominoDeposition.Endgame.ComparedSupplyTarget
public import TetrominoDeposition.Endgame.RestrictedSupplyTarget

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical Cell

universe u

/-- T:tt-order at the fraction α: marked clocks exist, every marked clock space carries a flat
solution, and the variance of the flat height at the origin is of order t^(2/3), with one pair
of constants and one cutoff for all marked spaces and flat solutions; with the form used on
the ring. -/
def TtOrderAt (α : unitInterval) : Prop :=
  InputsExist.{u} α ∧
  (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
    ∃ H : Ω → ℤ → Time → ℕ, FlatSolution P N M H) ∧
  CommonFlatOrder.{u} α ∧ Ring.Crossover.FlatOrder.{u} α

/-- The conclusions of T03 (curvature), T04 (comparison of the moments) and
T05 (restrictions, fresh and far covariances) for the line data of one
reference clock space, one walk law, one reader and one pair ε, e. The three
conjuncts are the conclusions of `CurvatureSupply`, `ComparedSupply` and
`RestrictedSupply`, with their let-bindings. -/
def ReferenceSupplies (v B : ℝ → ℝ) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Counts) (M : Ω → Bits) (g : ℕ → Counts × Marks → Offers.Row)
    (ν : Gaussian.Law) (d : ℝ≥0) (ε e : ℝ) : Prop :=
  let D := lineData v B N M
  let S := Triple.middleSample g P D ν
  let F := Triple.freshSample g P D ν
  let K := Triple.gainCov P D ν
  let r := Doubling.radius D.B ε
  let X := fun n => Triple.middleLaw (D.B n) (r n) (S n)
  let X' := fun n => Triple.freshLaw (D.B n) (r n) (F n)
  let U := fun n => Triple.middleCov (r n) (S n)
  let V := fun n => Triple.freshCov (r n) (F n)
  CurvatureBounds P D ν d ∧
  ((∀ n, IsProbabilityMeasure (X n)) ∧ (∀ n, IsProbabilityMeasure (X' n)) ∧
    Doubling.Compared X X' ε e) ∧
  (Doubling.Restriction D.B X U ∧ Doubling.Restriction D.B X' V ∧
    Doubling.Fresh K r V ∧ Doubling.Far K r U)

/-- T01. The physical scale and the two early bounds at that scale, and the three supplies on some
reference clock space, give T:tt-order at α. Only the reference space and its parameters are
bound existentially. -/
def TtOrderFromSupplies : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (S : Shells.Variables.Scales) (v : ℝ → ℝ), S.Physical v →
    DirectionBounds.{u} α v S.B → TwoProfileBounds.{u} α S.B →
    (∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
      (g : ℕ → Counts × Marks → Offers.Row) (ν : Gaussian.Law) (d : ℝ≥0) (ε e : ℝ),
      0 < d ∧ 0 < ε ∧ 5 * ε < e ∧ ReferenceSupplies v S.B P N M g ν d ε e) →
    TtOrderAt.{u} α

end TetrominoDeposition.Endgame

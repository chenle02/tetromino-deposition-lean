/-
Le Chen. The part without a model. The number of radii at which some band
exceeds its allowance, for arrays independent over the bands. Book, Chapter 16. A lemma of the
proof of P:tt-many, not a statement.
-/
module

public import TetrominoDeposition.Shells.Variables.Frequency

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Exchange

open Shells.Variables

open scoped Classical in
/-- V I j is the reader of the band I at the radius 2^j, in a system that may change with j.
So the tail is asked for each j alone, not for the supremum over j as in `Exponential`.
The constants depend on the tail, the exponent and the range only. -/
def BandCountSupply.{u} : Prop :=
  ∀ C c r d e ε J : ℝ, 0 < C → 0 < c → 0 < r → 0 < d → d < e → 0 < ε → 0 < J →
    ∃ Z₀ K : ℝ, 1 ≤ Z₀ ∧ 0 < K ∧ ∀ᶠ n : ℝ in atTop,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (V : Band → ℕ → Ω → ℝ), (∀ I j, Measurable (V I j)) →
        iIndepFun (fun I ω j => V I j ω) P →
        (∀ I j y, 1 ≤ y → P.real {ω | y < V I j ω} ≤ C * Real.exp (-c*y)) →
        ∀ Z, Z₀ ≤ Z →
          let R := indices d e n
          P.real {ω | ε * (R.card : ℝ) <
            ((R.filter fun j => ∃ I, allowance r Z I j < V I j ω).card : ℝ)} ≤ K * n ^ (-J)

end TetrominoDeposition.Exchange

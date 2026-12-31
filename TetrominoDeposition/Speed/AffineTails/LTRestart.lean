/-
Le Chen. Unit (iii) AffineTails lower tail: statement of the fresh-restart
product lemma at integer starts. No conditioning on a random start: union over
integer starts `i` via disjointed sets, each fresh prefix set `L i` read on
`pastScoreMs t` with uniform probability bound `ε`.
-/

module

public import TetrominoDeposition.Speed.AffineTails.ChainIndep
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

universe v

/-- Fresh prefix bounds at a suffix-selected integer site: with `A` and each
`R i` on `futScoreMs t` and each `L i` on `pastScoreMs t`, if a.e. on `A` some
`R i` holds and on `A ∩ D` every applicable `R i` lands in `L i`, then
`P.real (A ∩ D) ≤ ε * P.real A` whenever every `L i` has `P.real ≤ ε`. -/
def LTRestartProp : Prop :=
  ∀ {α : unitInterval} {S : Type v} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {N : S → Counts} {B : S → Bits}
    {read : Counts × Marks → ScoreField},
    (∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b) →
    MarkedClocks α P N B → ∀ (t : Time) {A D : Set S} {R L : ℤ → Set S} {ε : ℝ},
    MeasurableSet[futScoreMs (N := N) (B := B) read t] A →
    (∀ i : ℤ, MeasurableSet[futScoreMs (N := N) (B := B) read t] (R i)) →
    (∀ i : ℤ, MeasurableSet[pastScoreMs (N := N) (B := B) read t] (L i)) →
    (∀ᵐ ω ∂P, ω ∈ A → ∃ i : ℤ, ω ∈ R i) →
    (∀ᵐ ω ∂P, ω ∈ A → ω ∈ D → ∀ i : ℤ, ω ∈ R i → ω ∈ L i) →
    (∀ i : ℤ, P.real (L i) ≤ ε) →
    P.real (A ∩ D) ≤ ε * P.real A

end AffineTails
end TetrominoDeposition.Speed

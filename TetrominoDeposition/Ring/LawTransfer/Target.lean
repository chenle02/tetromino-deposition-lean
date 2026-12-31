/-
Le Chen. Row 6B: the law transfer of T:rc-powers. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PoissonEstimates.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.Ring

open Graphical Crossover

attribute [local instance] Lift.wordSpace Lift.wordSingleton

namespace LawTransfer

/-- Fixed count. Every IID stream with the letter law gives the height after
n letters the same law, so a fixed-count table proved on one stream holds on
every stream. -/
def fixedLaw.{u} (L : ℕ) [NeZero L] (α : unitInterval) : Prop :=
  ∀ (S S' : Type u) [MeasurableSpace S] [MeasurableSpace S'] (P : Measure S)
    (P' : Measure S') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (Z : S → Stream L) (Z' : S' → Stream L),
    IID P (letterLaw L (Cell.cellLaw α)) Z → IID P' (letterLaw L (Cell.cellLaw α)) Z' →
    ∀ n : ℕ, IdentDistrib (fun ω => height (Z ω) n) (fun ω => height (Z' ω) n) P P'

/-- Poisson clock. A count independent of an IID stream with law Poisson(Lt)
reads the surface of a word w whose prefix law at t is that of the stream.
One time at a time: no law across times is used. -/
def poissonLaw.{u} (L : ℕ) [NeZero L] (α : unitInterval) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (w : Ω → List (Letter L)) (t : Time), PoissonEstimates.prefixLaw α P w t →
  ∀ (S : Type u) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (Z : S → Stream L), IID Q (letterLaw L (Cell.cellLaw α)) Z →
  ∀ J : S → ℕ, Measurable J → IndepFun J Z Q → HasLaw J (poissonMeasure (L*t)) Q →
    IdentDistrib (fun ξ => height (Z ξ) (J ξ)) (fun ω => run (w ω) 0) Q P

/-- Both tables pass to any surface with the same law. The only clause that
is not a clause about the law is the plain measurability inside `Statistics`;
the second surface supplies it. -/
def tableLaw.{u} (L : ℕ) [NeZero L] : Prop :=
  ∀ (Ω Ω' : Type u) [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
    (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (H : Ω → Surface L) (H' : Ω' → Surface L),
    IdentDistrib H H' P P' → Measurable H' →
    (∀ (B : ℝ → ℝ) (T t k K : ℝ), PoissonEstimates.table P H B T t k K →
      PoissonEstimates.table P' H' B T t k K) ∧
    (∀ c C t : ℝ, Crossover.table P H c C t → Crossover.table P' H' c C t)

end LawTransfer

/-- Row 6B. The word and readout laws, and the projection of the Poisson
table of 5M from the marked word to every IID experiment with an
independent Poisson count, at the same B, T, t, k and K. -/
def LawTransfer.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (α : unitInterval),
    LawTransfer.fixedLaw.{u} L α ∧ LawTransfer.poissonLaw.{u} L α ∧
    LawTransfer.tableLaw.{u} L ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (w : Ω → List (Letter L)) (t : Time) (B : ℝ → ℝ) (T k K : ℝ),
      PoissonEstimates.prefixLaw α P w t →
      PoissonEstimates.table P (fun ω => run (w ω) 0) B T t k K →
    ∀ (S : Type u) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
      (Z : S → Stream L), IID Q (letterLaw L (Cell.cellLaw α)) Z →
    ∀ J : S → ℕ, Measurable J → IndepFun J Z Q → HasLaw J (poissonMeasure (L*t)) Q →
      PoissonEstimates.table Q (fun ξ => height (Z ξ) (J ξ)) B T t k K

end TetrominoDeposition.Ring

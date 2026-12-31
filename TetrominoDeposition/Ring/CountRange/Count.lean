/-
Le Chen. A stream with an independent Poisson count on the product space. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.GapLaw
public import TetrominoDeposition.Ring.PairLaw
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring.CountRange

universe u

variable {S : Type u} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
  {E : Type} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν] {Z : S → ℕ → E}

/-- On S × ℕ with the product of Q and a Poisson law, the stream read
from the first coordinate is still IID, and the second coordinate is a
Poisson count independent of it. -/
lemma stream_pair (h : IID Q ν Z) (r : NNReal) :
    IID (Q.prod (poissonMeasure r)) ν (fun p => Z p.1) ∧
      HasLaw Prod.snd (poissonMeasure r) (Q.prod (poissonMeasure r)) ∧
      IndepFun Prod.snd (fun p => Z p.1) (Q.prod (poissonMeasure r)) := by
  have hf : HasLaw (Prod.fst : S × ℕ → S) Q (Q.prod (poissonMeasure r)) :=
    (measurePreserving_fst (μ := Q) (ν := poissonMeasure r)).hasLaw
  refine ⟨?_, (measurePreserving_snd (μ := Q) (ν := poissonMeasure r)).hasLaw, ?_⟩
  · refine iid_of_prefix (h.1.comp measurable_fst) fun n => ?_
    exact (h.prefix_law n).comp hf
  · exact (indepFun_prod (μ := Q) (ν := poissonMeasure r) h.1 measurable_id).symm

end TetrominoDeposition.Ring.CountRange

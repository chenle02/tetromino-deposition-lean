/-
Le Chen. T:goe-flat and C:goe-variance by the short route, statements only: one comparison
with a step evolution, and the closing implications. Book, Chapters 1 and 18.
-/
module

public import TetrominoDeposition.Goe.StepEvolutionTarget
public import TetrominoDeposition.Goe.VarianceFromReferenceTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Goe

/-- **The comparison.** An evolution in the final units and a step evolution of rate two have the
same flat value at time one. This is `FlatTransfer.EqualAtOne` with the weaker second member. -/
def StepEqualAtOne : Prop :=
  ∀ (Ω S : Type) [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Q : Measure S) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Ω → Field) (k : ℝ → S → ℝ → ℝ → ℝ), UnitEvolution P K → StepEvolution Q k 2 →
    IdentDistrib (fun ω => forward (step 1 (K ω)) (fun _ => 0) 0)
      (fun s => forward (k 1 s) (fun _ => 0) 0) P Q

/-- Some step evolution of rate two has the flat value 4^(-1/3) X at time one, X of law ρ. -/
def ShortLaw (ρ : Measure ℝ) : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (Q : Measure S) (_ : IsProbabilityMeasure Q)
    (k : ℝ → S → ℝ → ℝ → ℝ), StepEvolution Q k 2 ∧
    IdentDistrib (fun s => forward (k 1 s) (fun _ => 0) 0)
      (fun x : ℝ => (4 : ℝ) ^ (-(1 / 3) : ℝ) * x) Q ρ

/-- **What the short route has to supply.** It takes the place of `ReferenceInput`, and it is a
hypothesis here, proved in Goe/FlatLawClosure.lean. -/
def ShortReference : Prop :=
  ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ IsGoeLaw ρ ∧ ShortLaw ρ

/-- **T:goe-flat from the two parts.** -/
def FlatLawFromShort : Prop := StepEqualAtOne → ShortReference → FlatLawTarget.{0}

/-- **C:goe-variance from the two parts**, with one GOE law for both limits. The conclusion is
that of `VarianceFromReference`. -/
def FlatVarianceFromShort : Prop :=
  StepEqualAtOne → ShortReference →
    ∃ (ρ : Measure ℝ) (_ : IsProbabilityMeasure ρ),
      IsGoeLaw ρ ∧ FlatLaw.{0} ρ ∧ VarianceLaw ρ

end TetrominoDeposition.Goe

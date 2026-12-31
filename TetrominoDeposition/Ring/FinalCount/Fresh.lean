/-
Le Chen. Adjoin an independent count and regroup three observations.
-/
module

public import TetrominoDeposition.Ring.FinalCount.Target
public import TetrominoDeposition.Graphical.Inputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace TetrominoDeposition.Ring.FinalCount

open Graphical

variable {S : Type u} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
  {L : ℕ} [NeZero L] {α : unitInterval} {Z : S → Stream L}

/-- A fresh Poisson coordinate independent of all the letters. -/
lemma fresh (hz : IID Q (letterLaw L (Cell.cellLaw α)) Z) (m : ℕ) :
    let P := Q.prod (poissonMeasure m)
    let U := fun p : S × ℕ => Z p.1
    IID P (letterLaw L (Cell.cellLaw α)) U ∧
      Measurable (@Prod.snd S ℕ) ∧ HasLaw Prod.snd (poissonMeasure m) P ∧
      IndepFun Prod.snd U P := by
  intro P U
  have h : MeasurePreserving Prod.fst P Q := measurePreserving_fst
  exact ⟨⟨hz.1.comp h.measurable, pull_indep h (fun i => hz.1.eval) hz.2.1,
    fun i => (hz.2.2 i).comp h.hasLaw⟩, measurable_snd,
    measurePreserving_snd.hasLaw, (indepFun_prod hz.1 measurable_id).symm⟩

/-- Independence from a joint observation is essential here. -/
lemma regroup {E F G : Type*} [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G]
    {X : S → E} {Y : S → F} {J : S → G}
    (mx : Measurable X) (my : Measurable Y) (mj : Measurable J)
    (h : IndepFun X Y Q) (hi : IndepFun J (fun ω => (X ω, Y ω)) Q) :
    IndepFun X (fun ω => (Y ω, J ω)) Q := by
  have lx := hasLaw_map (mx.aemeasurable (μ := Q))
  have ly := hasLaw_map (my.aemeasurable (μ := Q))
  have lj := hasLaw_map (mj.aemeasurable (μ := Q))
  have hy : IndepFun Y J Q := hi.symm.comp measurable_snd measurable_id
  refine (indepFun_iff_hasLaw_prodMk_prod lx (hy.hasLaw_prod ly lj)).mpr ?_
  exact (measurePreserving_prodAssoc (Q.map X) (Q.map Y) (Q.map J)).hasLaw.comp
    (hi.symm.hasLaw_prod (h.hasLaw_prod lx ly) lj)

end TetrominoDeposition.Ring.FinalCount

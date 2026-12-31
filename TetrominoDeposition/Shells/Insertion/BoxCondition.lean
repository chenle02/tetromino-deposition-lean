/-
Le Chen. S6 insertion. Condition on a finite rectangle of marked codes. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.Target
import Mathlib.Basic.ENNReal.BigOperators

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ)

namespace Box

variable {I : Type} [Fintype I] {ν : I → Measure Code} [∀ i, IsProbabilityMeasure (ν i)]

lemma condition_pi (E : I → Set Code) (hm : ∀ i, MeasurableSet (E i))
    (hp : ∀ i, 0 < ν i (E i)) :
    ProbabilityTheory.cond (Measure.pi ν) (univ.pi E) =
      Measure.pi (fun i => ProbabilityTheory.cond (ν i) (E i)) := by
  symm
  refine Measure.pi_eq fun S _ => ?_
  have hi : (∏ i, ν i (E i))⁻¹ = ∏ i, (ν i (E i))⁻¹ :=
    ENNReal.prod_inv_distrib fun i _ _ _ _ => Or.inl (hp i).ne'
  rw [ProbabilityTheory.cond_apply (MeasurableSet.univ_pi hm),← Set.pi_inter_distrib,
    Measure.pi_pi,Measure.pi_pi,hi,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    (ProbabilityTheory.cond_apply (hm i) (ν i) (S i)).symm

omit [Fintype I] in
lemma condition_prod {σ : Measure AxisZ} [IsProbabilityMeasure σ]
    {ρ : Measure (I → Code)} [IsProbabilityMeasure ρ]
    {E : Set (I → Code)} (hm : MeasurableSet E) :
    ProbabilityTheory.cond (σ.prod ρ) (univ ×ˢ E) =
      σ.prod (ProbabilityTheory.cond ρ E) := by
  symm
  refine Measure.prod_eq fun s t _ _ => ?_
  rw [ProbabilityTheory.cond_apply (MeasurableSet.univ.prod hm),
    Set.prod_inter_prod,univ_inter,Measure.prod_prod,Measure.prod_prod,measure_univ,
    one_mul,ProbabilityTheory.cond_apply hm,mul_left_comm]

end Box

end TetrominoDeposition.Shells.Insertion

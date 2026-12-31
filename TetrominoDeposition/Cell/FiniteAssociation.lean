module

public import TetrominoDeposition.Cell.EitherPair

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

variable {ι : Type} {D : Set ClockField}

open scoped symmDiff

variable (g : Bins ι) {X : Ω → ClockField} {A C : Set ClockField}

omit [IsProbabilityMeasure P] in
lemma MonotoneByInsertion.inter {up : Bool} (ha : MonotoneByInsertion P α X up A)
    (hc : MonotoneByInsertion P α X up C) : MonotoneByInsertion P α X up (A ∩ C) := by
  intro p hp
  filter_upwards [ha p hp, hc p hp] with u hu hv
  filter_upwards [hu, hv] with ω h₁ h₂
  cases up <;> simp only [Bool.false_eq_true,ite_false,ite_true,mem_inter_iff] at h₁ h₂ ⊢ <;>
    exact fun e => ⟨h₁ e.1,h₂ e.2⟩

lemma family_bound (h : MarkedClocks α P N B) (D : ι → Set ClockField)
    (hm : ∀ i, MeasurableSet (D i)) {up : Bool}
    (hd : ∀ i, MonotoneByInsertion P α (clocksOf N B) up (D i)) (s : Finset ι) :
    let X := clocksOf N B
    let F := ⋂ i ∈ s, D i
    MeasurableSet F ∧ MonotoneByInsertion P α X up F ∧
      (∏ i ∈ s, P.real (X ⁻¹' D i)) ≤ P.real (X ⁻¹' F) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ, Finset.prod_empty,
      preimage_univ,probReal_univ]
    refine ⟨MeasurableSet.univ, ?_, le_rfl⟩
    intro p _
    exact Eventually.of_forall fun u => Eventually.of_forall fun ω => by simp
  | @insert i s hi ih =>
    dsimp only at ih ⊢
    rw [Finset.set_biInter_insert,Finset.prod_insert hi]
    exact ⟨(hm i).inter ih.1,(hd i).inter ih.2.1,
      (mul_le_mul_of_nonneg_left ih.2.2 measureReal_nonneg).trans
        (same_direction h (hm i) ih.1 (hd i) ih.2.1)⟩

end TetrominoDeposition.Cell

module

public import TetrominoDeposition.Cell.UpPair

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
lemma MonotoneByInsertion.compl (h : MonotoneByInsertion P α X false A) :
    MonotoneByInsertion P α X true Aᶜ := by
  intro p hp
  filter_upwards [h p hp] with u hu
  filter_upwards [hu] with ω hω
  simp only [Bool.false_eq_true,ite_false,ite_true,mem_compl_iff] at hω ⊢
  exact mt hω

theorem same_direction (h : MarkedClocks α P N B) (ma : MeasurableSet A) (mc : MeasurableSet C)
    {up : Bool} (ha : MonotoneByInsertion P α (clocksOf N B) up A)
    (hc : MonotoneByInsertion P α (clocksOf N B) up C) :
    let X := clocksOf N B
    P.real (X ⁻¹' A) * P.real (X ⁻¹' C) ≤ P.real (X ⁻¹' (A ∩ C)) := by
  cases up
  · have he := increasing_pair h ma.compl mc.compl ha.compl hc.compl
    have mx := clocks_meas h
    dsimp only at he ⊢
    rw [← compl_union,preimage_compl,preimage_compl,preimage_compl,preimage_union,
      probReal_compl_eq_one_sub (mx ma),probReal_compl_eq_one_sub (mx mc),
      probReal_compl_eq_one_sub ((mx ma).union (mx mc))] at he
    rw [preimage_inter]
    linarith [measureReal_union_add_inter (μ := P) (s := clocksOf N B ⁻¹' A) (mx mc)]
  · exact increasing_pair h ma mc ha hc

end TetrominoDeposition.Cell

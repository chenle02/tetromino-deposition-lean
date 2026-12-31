/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.BillMean
public import TetrominoDeposition.Cell.BillBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention
open scoped ENNReal

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J : List Slot} {z : Slot} {i : ℤ} {Λ : Finset ℤ}
  {x : TrialField} {α β δ : unitInterval}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits}

def splitPair (H : Ω → ParentHistory) (z : Ω × TrialField) :=
  (proposalData (H z.1) z.2).1

lemma pair_distribution (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (δ : unitInterval) :
    let H := parentRecord N B R
    IdentDistrib (splitPair H) (fun z : Ω × Ω => (H z.1,H z.2))
      (P.prod (fieldLaw δ)) (P.prod P) := by
  intro H
  let μ := P.map H
  have mh : Measurable H := parentRecord_meas h hr
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    mh.aemeasurable).mpr inferInstance
  have mp : MeasurePreserving H P μ := ⟨mh,rfl⟩
  have hd : MeasurePreserving (splitPair H) (P.prod (fieldLaw δ)) (μ.prod μ) :=
    measurePreserving_fst.comp (proposalLaw α β δ Ω P N B R h hr)
  exact ⟨hd.measurable.aemeasurable,(mp.prod mp).measurable.aemeasurable,
    hd.map_eq.trans (mp.prod mp).map_eq.symm⟩

lemma ordinary_distribution (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (δ : unitInterval) :
    let H := parentRecord N B R
    IdentDistrib (fun z => (splitPair H z).1) H (P.prod (fieldLaw δ)) P := by
  intro H
  have hf := (pair_distribution h hr δ).comp measurable_fst
  have mh : Measurable H := parentRecord_meas h hr
  have hp : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  have he : IdentDistrib (H ∘ Prod.fst) H (P.prod P) P := by
    refine ⟨(mh.comp measurable_fst).aemeasurable,mh.aemeasurable,?_⟩
    rw [← Measure.map_map mh measurable_fst,hp.map_eq]
  exact hf.trans he

lemma actual_bill (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (δ : unitInterval) (u : ℝ) (hrt : r ≤ T) :
    let H := parentRecord N B R
    let G := fullBill u r T ∘ splitPair H
    AEMeasurable G (P.prod (fieldLaw δ)) ∧
      (∫⁻ z, G z ∂P.prod (fieldLaw δ)) = 3 * (↑(T-r) : ℝ≥0∞) := by
  intro H G
  have hd := (pair_distribution h hr δ).comp (fullBill_meas u r T)
  exact ⟨hd.aemeasurable_fst,hd.lintegral_eq.trans (independent_bill h hr u hrt)⟩

end TetrominoDeposition.Cell

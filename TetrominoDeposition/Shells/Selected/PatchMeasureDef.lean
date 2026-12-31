/-
Le Chen. Record an event on the changed positive half and the fixed negative half. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchDef

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Cell (RecordZ AxisZ)

variable {τ : RecordZ × RecordZ → RecordZ × RecordZ} {B E : Set AxisZ}

def Changed (τ : RecordZ × RecordZ → RecordZ × RecordZ) (B E : Set AxisZ) :
    Set (AxisZ × RecordZ) :=
  {w | w.1 ∈ B ∧ ((τ (w.1.1,w.2)).2,w.1.2) ∈ E}

lemma changed_meas (hτ : Measurable τ) (hB : MeasurableSet B) (hE : MeasurableSet E) :
    MeasurableSet (Changed τ B E) := by
  have h : Measurable (fun w : AxisZ × RecordZ => ((τ (w.1.1,w.2)).2,w.1.2)) :=
    (hτ.comp (measurable_fst.fst.prodMk measurable_snd)).snd.prodMk measurable_fst.snd
  exact (measurable_fst hB).inter (h hE)

def patchChange (τ : RecordZ × RecordZ → RecordZ × RecordZ) (w : AxisZ × RecordZ) :
    AxisZ × RecordZ :=
  let r := τ (w.1.1,w.2)
  ((r.1,w.1.2),r.2)

lemma patchChange_iff (ht : Involutive τ) (w : AxisZ × RecordZ) :
    patchChange τ w ∈ Changed τ B E ↔
      ((τ (w.1.1,w.2)).1,w.1.2) ∈ B ∧ (w.2,w.1.2) ∈ E := by
  simp only [patchChange,Changed,mem_ofPred_eq,Prod.mk.eta,ht (w.1.1,w.2)]

lemma patch_permute (Q : Measure RecordZ) [IsProbabilityMeasure Q] :
    MeasurePreserving (fun w : AxisZ × RecordZ => ((w.1.1,w.2),w.1.2))
      ((Q.prod Q).prod Q) ((Q.prod Q).prod Q) := by
  have e := measurePreserving_prodAssoc Q Q Q
  have s : MeasurePreserving Prod.swap (Q.prod Q) (Q.prod Q) := Measure.measurePreserving_swap
  exact (MeasurePreserving.symm _ e).comp (((MeasurePreserving.id Q).prod s).comp e)

lemma patchChange_law {Q : Measure RecordZ} [IsProbabilityMeasure Q]
    (hτ : MeasurePreserving τ (Q.prod Q) (Q.prod Q)) :
    MeasurePreserving (patchChange τ) ((Q.prod Q).prod Q) ((Q.prod Q).prod Q) :=
  (patch_permute Q).comp ((hτ.prod (MeasurePreserving.id Q)).comp (patch_permute Q))

end TetrominoDeposition.Shells.Selected

/-
Le Chen. A single family of readers before selection of the centres. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ReadAfter
public import TetrominoDeposition.Shells.Count.ReadMiddle

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid)
open Graphical (test_exists test_forall test_const test_imp)

variable {Y : Type*} [MeasurableSpace Y] {b : AxisZ × Y → Rewards}

lemma reads_evidence (hb : MeasurableRewards b) (hc : ∀ X, RegularAxis X → Cutting X)
    (v N r B W C : ℝ) :
    ∃ E, ReadsEvidence v N r B W C b E := by
  let A (z : Centre) (i : Script) := narrowSet N r W C z i ∩ middleSet v N r B W C z i
  refine ⟨fun z => pairSet N (z.1-2*r) (C*B) b (A z),fun z => ⟨?_,?_⟩⟩
  · exact pairSet_meas hb _ _ _ fun i =>
      (narrowSet_meas N r W C z i).inter (middleSet_meas v N r B W C z i)
  intro w hx
  exact pairSet_iff (P := fun X p => Narrow r W C z p ∧ Middle v r B W C z X p) hx
    (fun i hi => and_congr (narrowSet_iff hx hi) (middleSet_iff hx (hc _ hx) v N r B W C z i))

end TetrominoDeposition.Shells.Count

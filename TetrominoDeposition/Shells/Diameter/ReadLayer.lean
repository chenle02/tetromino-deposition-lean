/-
Le Chen. Measurable layer comparisons in backward time. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Lists

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

def LayerRead (c : AxisZ → Layer) : Prop :=
  Measurable (fun X => time (c X)) ∧ Measurable (fun X => (ofLex (c X)).2)

lemma layer_const (a : Layer) : LayerRead (fun _ => a) :=
  ⟨measurable_const,measurable_const⟩

lemma layer_before {t : AxisZ → ℝ} (h : Measurable t) :
    LayerRead (fun X => before (t X)) := ⟨h,measurable_const⟩

lemma layer_after {t : AxisZ → ℝ} (h : Measurable t) :
    LayerRead (fun X => after (t X)) := ⟨h,measurable_const⟩

namespace LayerRead

variable {a b : AxisZ → Layer}

lemma le (ha : LayerRead a) (hb : LayerRead b) : MeasurableSet {X | a X ≤ b X} := by
  simp only [Prod.Lex.le_iff,ofPred_or,ofPred_and]
  exact (measurableSet_lt ha.1 hb.1).union
    ((measurableSet_eq_fun ha.1 hb.1).inter (measurableSet_le ha.2 hb.2))

lemma lt (ha : LayerRead a) (hb : LayerRead b) : MeasurableSet {X | a X < b X} := by
  simp only [Prod.Lex.lt_iff,ofPred_or,ofPred_and]
  exact (measurableSet_lt ha.1 hb.1).union
    ((measurableSet_eq_fun ha.1 hb.1).inter (measurableSet_lt ha.2 hb.2))

lemma eq (ha : LayerRead a) (hb : LayerRead b) : MeasurableSet {X | a X = b X} := by
  simp only [le_antisymm_iff,ofPred_and]
  exact (ha.le hb).inter (hb.le ha)

end LayerRead

end TetrominoDeposition.Shells.Diameter

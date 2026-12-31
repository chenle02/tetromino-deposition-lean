/-
Le Chen. Separate actual marked launches, including stays, by time and tag. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Transfers.ReadSegment

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Transfers

open Cell (AxisZ)
open Diameter (readDecision)
open Graphical (test_exists test_const)

def collision (i j : SegmentCode) : Set AxisZ :=
  {X | ∃ e ∈ i.2.2.2, ∃ f ∈ j.2.2.2,
    e.1.stamp X = f.1.stamp X ∧ e.1.tag = f.1.tag}

lemma collision_meas (i j : SegmentCode) : MeasurableSet (collision i j) := by
  unfold collision
  exact test_exists fun e => (test_const (e ∈ i.2.2.2)).inter (test_exists fun f =>
    (test_const (f ∈ j.2.2.2)).inter
      ((measurableSet_eq_fun e.1.stamp_meas f.1.stamp_meas).inter
        (test_const (e.1.tag = f.1.tag))))

variable {i j : SegmentCode} {X : AxisZ}

lemma segment_uses {t : ℝ} {z : Cell.Tag} :
    (freeSegment i X).Uses t z ↔ ∃ e ∈ i.2.2.2, e.1.stamp X = t ∧ e.1.tag = z := by
  constructor
  · rintro ⟨d,hd,ht,hz⟩
    change d ∈ i.2.2.2.map (readDecision X) at hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    change some e.1.tag = some z at hz
    exact ⟨e,he,ht,Option.some.inj hz⟩
  · rintro ⟨e,he,rfl,rfl⟩
    refine ⟨readDecision X e,?_,rfl,rfl⟩
    change readDecision X e ∈ i.2.2.2.map (readDecision X)
    exact List.mem_map.mpr ⟨e,he,rfl⟩

lemma no_collision_iff :
    X ∉ collision i j ↔ (freeSegment i X).SeparateUses (freeSegment j X) := by
  constructor
  · intro h t z hu hv
    obtain ⟨e,he,ht,hz⟩ := segment_uses.mp hu
    obtain ⟨f,hf,ht',hz'⟩ := segment_uses.mp hv
    exact h ⟨e,he,f,hf,ht.trans ht'.symm,hz.trans hz'.symm⟩
  · rintro h ⟨e,he,f,hf,ht,hz⟩
    exact h _ _ (segment_uses.mpr ⟨e,he,ht,hz⟩) (segment_uses.mpr ⟨f,hf,rfl,rfl⟩)

end TetrominoDeposition.Shells.Transfers

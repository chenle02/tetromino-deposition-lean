/-
Le Chen. Occurrence indices cover precisely the launches on regular records. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Diameter.ReadOccurrence

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ Tag)
open Graphical (Counts Time)

variable {X : AxisZ} {t : ℝ} {z : Tag}

lemma Occurrence.launch (j : Occurrence) (hX : RegularAxis X) (hj : j.active X) :
    Launch X (j.stamp X) j.tag := by
  have h : Graphical.ring (streams j.1 j.tag.2 X) j.tag.1 (j.atTime X) :=
    (Graphical.arrival_spec (streams_regular hX _ _) hj).1
  have hp : 0 < (j.atTime X : ℝ) := h.1
  unfold streams at h
  by_cases hs : j.1 = true
  · rw [Occurrence.stamp,ite_eq_left hs,Launch,ite_eq_left hp,abs_of_pos hp,Real.toNNReal_coe]
    simpa only [ite_eq_left hs] using h
  · rw [Occurrence.stamp,ite_eq_right hs,Launch,ite_eq_right (not_lt.mpr (neg_nonpos.mpr hp.le)),
      abs_neg,abs_of_pos hp,Real.toNNReal_coe]
    simpa only [ite_eq_right hs] using h

lemma occurrence_of_launch (hX : RegularAxis X) (h : Launch X t z) :
    ∃ j : Occurrence, j.active X ∧ j.stamp X = t ∧ j.tag = z := by
  let s := decide (0 < t)
  let n := streams s z.2 X
  have hr : Graphical.ring n z.1 |t|.toNNReal := by
    unfold n streams
    simpa only [s,decide_eq_true_eq,Launch] using h
  obtain ⟨k,hk⟩ := exists_nat_ge |t|.toNNReal
  obtain ⟨hi,he⟩ := Graphical.arrival_of_ring (streams_regular hX s z.2) hr hk
  let j : Occurrence := (s,z,k,Function.leftLim (n z.1) |t|.toNNReal)
  have hj : j.atTime X = |t|.toNNReal := he
  refine ⟨j,hi,?_,rfl⟩
  rw [Occurrence.stamp,hj,Real.coe_toNNReal _ (abs_nonneg _)]
  change (if s then |t| else -|t|) = t
  simp only [s,decide_eq_true_eq]
  split
  · exact abs_of_pos ‹_›
  · rw [abs_of_nonpos (le_of_not_gt ‹_›),neg_neg]

end TetrominoDeposition.Shells.Diameter

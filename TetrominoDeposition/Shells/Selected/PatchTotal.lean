/-
Le Chen. Regularity of a replacement using the same cut for both marks. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchCounts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Graphical (Counts Time regular ring)

variable {n m : Counts} {b : ℤ → Time} {i : ℤ} {t : Time}

lemma patchCounts_unit (hn : regular n) (hm : regular m)
    (hr : ring (patchCounts n m b) i t) :
    patchCounts n m b i t = leftLim (patchCounts n m b i) t + 1 := by
  rw [patchCounts_left hn hm b i hr.1,patchCounts]
  rw [patchCounts_ring hn hm] at hr
  by_cases h : t ≤ b i
  · simp only [ite_eq_left h] at hr ⊢
    exact ((hm i).2.2.2.2 t hr).1
  simp only [ite_eq_right h] at hr ⊢
  have hl := (hn i).2.1.le_leftLim (lt_of_not_ge h)
  rw [((hn i).2.2.2.2 t hr).1,Nat.sub_add_comm hl,add_assoc]

lemma patchCounts_regular (hn : regular n) (hm : regular m)
    (ha : PatchApart n m) (b : ℤ → Time) : regular (patchCounts n m b) := by
  refine patch_regular (fun i => ?_) (patchCounts_mono hn hm b) (patchCounts_right hn hm b)
    (fun _ _ => patchCounts_unit hn hm) ?_
  · rw [patchCounts,ite_eq_left (show 0 ≤ b i from bot_le)]
    exact (hm i).1
  intro i j t hi hj
  rw [patchCounts_ring hn hm] at hi hj
  split at hi <;> split at hj
  · exact patch_distinct hm hi hj
  · exact (ha j i t hj hi).elim
  · exact (ha i j t hi hj).elim
  · exact patch_distinct hn hi hj

end TetrominoDeposition.Shells.Selected

/-
Le Chen. A new marked point at a quiet time gives a regular total count. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchPoint

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Graphical (Counts Time regular ring)

variable {n : Counts} {i j : ℤ} {t u : Time}

lemma addPoint_unit (hn : regular n) (hu : 0 < u) (hq : ∀ i, ¬ ring n i u)
    (hr : ring (addPoint n j u) i t) :
    addPoint n j u i t = leftLim (addPoint n j u i) t + 1 := by
  rw [addPoint_left hn j u i hr.1,addPoint]
  rcases (addPoint_ring hn j hu).mp hr with hj|⟨rfl,rfl⟩
  · have hne : u ≠ t := fun h => hq i (h.symm ▸ hj)
    simp only [((hn i).2.2.2.2 t hj).1,le_iff_lt_or_eq,hne,or_false]
    rw [add_right_comm]
  have he : n i t = leftLim (n i) t := le_antisymm
    (le_of_not_gt (fun h => hq i ⟨hu,h⟩)) ((hn i).2.1.leftLim_le le_rfl)
  simp [he]

lemma addPoint_regular (hn : regular n) (hu : 0 < u) (hq : ∀ i, ¬ ring n i u) (j : ℤ) :
    regular (addPoint n j u) := by
  refine patch_regular (fun i => ?_) (addPoint_mono hn j u) (addPoint_right hn j u)
    (fun _ _ => addPoint_unit hn hu hq) ?_
  · simp [addPoint,hu.not_ge,(hn i).1]
  intro i k t hi hk
  rcases (addPoint_ring hn j hu).mp hi with hi|⟨ht,he⟩ <;>
    rcases (addPoint_ring hn j hu).mp hk with hk|⟨hs,hf⟩
  · exact patch_distinct hn hi hk
  · exact (hq i (hs ▸ hi)).elim
  · exact (hq k (ht ▸ hk)).elim
  · exact he.trans hf.symm

end TetrominoDeposition.Shells.Selected

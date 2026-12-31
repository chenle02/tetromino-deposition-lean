/-
Le Chen. First shared maximizing site in two backward searches. Book, Chapters 13, 14 and 15.
The comparison follows an idea that Chapter 13 credits to the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.FirstSharedTarget
public import TetrominoDeposition.Cell.WordDualityClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {Y V : Pair} {Z : Board} {p : Race} {h : Profile ℝ}
  {i j k y : ℤ} {e : Bool} {x r s a δ : ℝ} {w : List Launch}

lemma common_neighbour
    (hl : evaluates Y.left (readRow (i,e) h) x)
    (hr : evaluates Y.right (readRow (i,e) h) r)
    (hp : ¬ shared Y (readRow (i,e) h) x r)
    (hg : sharedAt (act Y i e) h x r j) :
    e = true ∧ (j = i-1 ∨ j = i+1) := by
  obtain ⟨ha,hb⟩ := hg
  change paid (spread Y.left i e) h j = _ at ha
  change paid (spread Y.right i e) h j = _ at hb
  by_cases he : j = i
  · subst j
    rw [paid_self] at ha hb
    exact (hp ⟨i,le_antisymm (hl.2 ⟨i,rfl⟩) (ha.symm.trans_le (paid_le_row _ _ _ _)),
      le_antisymm (hr.2 ⟨i,rfl⟩) (hb.symm.trans_le (paid_le_row _ _ _ _))⟩).elim
  by_contra hne
  have hm : e = true → j ≠ i-1 ∧ j ≠ i+1 := by grind
  rw [paid,at_other _ he hm] at ha hb
  apply hp
  refine ⟨j,?_⟩
  simp only [sharedAt,readRow,ite_eq_right he,ha,hb,and_self]

lemma not_both_wait (hm : j = i-1 ∨ j = i+1)
    (hp : ¬ shared Y (readRow (i,true) h) x r)
    (hg : sharedAt (act Y i true) h x r j) :
    ¬ (Y.left i ≤ Y.left j ∧ Y.right i ≤ Y.right j) := by
  rintro ⟨hu,hv⟩
  apply hp
  refine ⟨j,?_⟩
  have he : j ≠ i := by omega
  simp only [sharedAt,act,at_neighbor _ hm,max_eq_left hu,max_eq_left hv] at hg
  simp only [sharedAt,readRow,ite_eq_right he]
  exact hg

lemma not_both_jump (hm : j = i-1 ∨ j = i+1)
    (hl : evaluates Y.left (readRow (i,true) h) x)
    (hr : evaluates Y.right (readRow (i,true) h) r)
    (hp : ¬ shared Y (readRow (i,true) h) x r)
    (hg : sharedAt (act Y i true) h x r j) :
    ¬ (Y.left j ≤ Y.left i ∧ Y.right j ≤ Y.right i) := by
  rintro ⟨hu,hv⟩
  apply hp
  simp only [sharedAt,act,at_neighbor _ hm,max_eq_right hu,max_eq_right hv] at hg
  exact ⟨i,le_antisymm (hl.2 ⟨i,rfl⟩) (hg.1.symm.trans_le (paid_step_le _ _ hm)),
    le_antisymm (hr.2 ⟨i,rfl⟩) (hg.2.symm.trans_le (paid_step_le _ _ hm))⟩

end Competition

end TetrominoDeposition.Cell

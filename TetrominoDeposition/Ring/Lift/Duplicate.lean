/-
Le Chen. Equality of all rewards and visited sets under duplication. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Lift.Residues
public import TetrominoDeposition.Ring.Lift.Record
public import TetrominoDeposition.Ring.PairSeparation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Lift

open Graphical

variable {L : ℕ}

/-- Write the lower letter first, followed by its translate. -/
def doubled (w : List (Letter L)) : List (Letter (2*L)) :=
  w.flatMap fun a => [(lower a.1,a.2),(twin (lower a.1),a.2)]

lemma doubled_last (w : List (Letter L)) (i : ZMod L) (e : Bool) :
    doubled (w ++ [(i,Cell.cell e)]) =
      (doubled w ++ [(lower i,Cell.cell e)]) ++ [(twin (lower i),Cell.cell e)] := by
  simp [doubled]

lemma miss_after_upper (hL : 3 ≤ L) {i : ZMod L} {x : ℤ}
    (hi : twin (lower i) = (x : ZMod (2*L))) (e : Bool) {c : ℤ}
    (hc : c ∈ readers (Cell.cell e)) : lower i ≠ ((x+c : ℤ) : ZMod (2*L)) := by
  have h := pair_separate (lower i) (.inr ⟨hL,e,rfl⟩) hc
    (show (0:ℤ) ∈ footprint (Cell.cell e) by simp [(Cell.cell_data e).1])
  rw [hi,Int.cast_zero,add_zero] at h
  rw [Int.cast_add]
  exact h.symm

variable [NeZero L]

lemma record_pair (hL : 3 ≤ L) (w : List (Letter L)) (i : ZMod L) (e : Bool)
    (ih : ∀ x q V, record (doubled w) x q V ↔ record w x q V) (x q : ℤ) (V : Set ℤ) :
    record (doubled (w ++ [(i,Cell.cell e)])) x q V ↔
      record (w ++ [(i,Cell.cell e)]) x q V := by
  rw [doubled_last]
  by_cases hi : i = (x : ZMod L)
  · rw [record_hit hi]
    rcases lower_of_hit hi with hl|hu
    · have hu : twin (lower i) ≠ (x : ZMod (2*L)) := hl ▸ twin_ne (lower i)
      rw [record_skip hu, record_hit hl]
      simp only [ih]
    · rw [record_hit hu]
      apply exists_congr
      intro c
      apply and_congr_right
      intro hc
      simp only [record_skip (miss_after_upper hL hu e hc),ih]
  · have hh := mt (hit_of_lower (i:=i) (x:=x)) hi
    rw [record_skip (not_or.mp hh).2, record_skip (not_or.mp hh).1,
      record_skip hi, ih]

lemma record_doubled (hL : 3 ≤ L) (w : List (Letter L))
    (hw : ∀ a ∈ w, isCell a.2) :
    ∀ x q V, record (doubled w) x q V ↔ record w x q V := by
  induction w using List.reverseRecOn with
  | nil => simp only [doubled,List.flatMap_nil,record_nil,iff_self,implies_true]
  | append_singleton w a ih =>
    rcases a with ⟨i,g⟩
    obtain ⟨e,rfl⟩ := show isCell g from hw (i,g) (by simp)
    exact record_pair hL w i e (ih fun a ha => hw a (by simp [ha]))

lemma wins_doubled (hL : 3 ≤ L) (w : List (Letter L)) (hw : ∀ a ∈ w, isCell a.2)
    (v : Visit) (a : ℝ) :
    wins (some v) 0 0 a (doubled w) ↔ wins (some v) 0 0 a w := by
  rcases v with ⟨I,c,d⟩
  simp only [wins_record,record_doubled hL w hw]

end TetrominoDeposition.Ring.Lift

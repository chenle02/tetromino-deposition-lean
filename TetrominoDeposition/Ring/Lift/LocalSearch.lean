/-
Le Chen. A finite search gives exactly the same rewards and visited sets on a long period.
Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Lift.LocalCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Lift

open Graphical

variable {M : ℕ} [NeZero M] {m n : Counts} {r b : Cell.Bits}
  {T : Time} {k : ℕ} {x : ℤ}

def Near (M : ℕ) (m : Counts) (r : Cell.Bits) (n : Counts) (b : Cell.Bits)
    (x : ℤ) (k : ℕ) :=
  ∀ z, |z-x| ≤ 4 * (k : ℤ) → SameSite M m r n b z

omit [NeZero M] in
lemma Near.root (h : Near M m r n b x k) : SameSite M m r n b x :=
  h x (by simp)

omit [NeZero M] in
lemma Near.child {z : ℤ} {e : Bool} (h : Near M m r n b x (k+1))
    (hz : z ∈ readers (Cell.cell e)) : Near M m r n b (x+z) k :=
  fun y hy => h y (child_near (show x-x ∈ footprint (Cell.cell e) by
    simp [(Cell.cell_data e).1]) hz hy)

lemma empty_clock (hm : regular m) (he : SameSite M m r n b x)
    (h0 : total (sites M m) T = 0) :
    ∀ t ∈ Ioc 0 T, ¬ ring n x t := by
  intro t ht hr
  have hf := (he.jump t).mpr hr
  have hle := total_mono M hm ht.2
  rw [total_jump (i:=(x:ZMod M)) hm hf,h0] at hle
  omega

/-- Induct on the number of letters in the finite word. A letter at x
also removes one search step. A letter elsewhere removes no search step. -/
lemma local_search (hn : regular n) (hm : regular m)
    (h : Near M m r n b x k) (hd : ¬ chain n 0 k x (Ioc 0 T)) (q : ℤ) (V : Set ℤ) :
    record (word M m r T) x q V ↔ lineRecord n b (Ioc 0 T) x q V := by
  generalize hj : total (sites M m) T = j
  induction j generalizing T x k q V with
  | zero =>
    rw [line_empty (empty_clock hm h.root hj)]
    simpa only [word,hj,List.range_zero,List.map_nil] using
      (record_nil (M:=M) (x:=x) (q:=q) (V:=V))
  | succ j ih =>
    obtain ⟨u,s,cut,i,hi⟩ := last_cut hm (show 0 < total (sites M m) T by omega)
    have hs := Nat.succ.inj ((cut.total_eq hm hi).symm.trans hj)
    rw [cut.word_eq hm hi]
    by_cases hit : i = (x : ZMod M)
    · have hl := cut.last_line hm h.root hi hit
      rw [record_hit hit,line_hit hn hl]
      cases k with
      | zero => exact (hd trivial).elim
      | succ k =>
        apply exists_congr
        intro c
        apply and_congr_right
        intro hc
        have ha := h.child hc
        have hd' : ¬ chain n 0 k (x+c) (Ioc 0 s) :=
          fun e => hl.shorter hd hc (chain_mono e (fun _ ht => ⟨ht.1,ht.2.trans_lt cut.lt⟩))
        apply exists_congr
        intro U
        exact and_congr_left fun _ =>
          (ih ha hd' _ U hs).trans (cut.open_window hm ha.root _ U).symm
    · rw [record_skip hit,cut.skip_window hm h.root hi hit]
      exact ih h (fun e => hd (chain_mono e (Ioc_subset_Ioc_right (cut.lt.le.trans cut.le)))) q V hs

end TetrominoDeposition.Ring.Lift

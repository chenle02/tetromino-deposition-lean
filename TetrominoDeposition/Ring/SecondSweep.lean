/-
Le Chen. Propagation through the final sweep. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.Determined

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} {g : Mark} {h k : Surface L} {Y Z : ℝ}

lemma sweep_ready (hg : Cell.interacting g) (hw : Landing.width g < L)
    (a : ZMod L) (n : ℕ) (he : linked Y Z h k)
    (hh : Y + (cap g 0 : ℝ) ≤ h (a+n)) (hk : Z + (cap g 0 : ℝ) ≤ k (a+n)) :
    let p := run (sweep g a n) h
    let q := run (sweep g a n) k
    linked Y Z p q ∧ Y + (cap g 0 : ℝ) ≤ p a ∧ Z + (cap g 0 : ℝ) ≤ q a ∧
      ∀ x, (x,g) ∈ sweep g a n → Y < p x := by
  induction n generalizing a with
  | zero =>
    simpa only [sweep,run,List.foldl_nil,Nat.cast_zero,add_zero,List.not_mem_nil,
      false_implies,implies_true,and_true] using And.intro he (And.intro hh hk)
  | succ n ih =>
    have ea : a + (n.succ : ZMod L) = a + 1 + (n : ZMod L) := by
      rw [Nat.cast_succ,add_comm (n : ZMod L),add_assoc]
    rw [ea] at hh hk
    let p := run (sweep g (a+1) n) h
    let q := run (sweep g (a+1) n) k
    obtain ⟨hl,hp,hq,hv⟩ := ih (a+1) hh hk
    have hy : Y ≤ level g a p :=
      (le_add_of_nonneg_right (rise_nonneg hg)).trans (pass_left hg hw hp)
    have hz : Z ≤ level g a q :=
      (le_add_of_nonneg_right (rise_nonneg hg)).trans (pass_left hg hw hq)
    dsimp only
    rw [sweep_tail,sweep_tail]
    refine ⟨linked_step hg hw a hl hy hz,?_,?_,?_⟩
    · rw [anchor_level]
      exact add_le_add hy le_rfl
    · rw [anchor_level]
      exact add_le_add hz le_rfl
    · intro x hx
      rw [sweep,List.mem_append,List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact (hv x hx).trans_le (launch_grows (a := (a,g)) hw p x)
      · rw [(Prod.mk.inj hx).1,anchor_level]
        exact hy.trans_lt (lt_add_of_pos_right _ (cap_pos g 0))

lemma sweep_equal [NeZero L] (hg : Cell.interacting g) (hw : Landing.width g < L)
    (he : linked Y Z h k)
    (hh : Y + (cap g 0 : ℝ) ≤ h 0) (hk : Z + (cap g 0 : ℝ) ≤ k 0)
    (x : ZMod L) :
    run (sweep g 1 (L-1)) h x - Y = run (sweep g 1 (L-1)) k x - Z := by
  have ea : (1 : ZMod L) + ((L-1 : ℕ) : ZMod L) = 0 := by
    rw [← Nat.cast_one,← Nat.cast_add,show 1 + (L-1) = L by have := NeZero.pos L; omega,
      ZMod.natCast_self]
  obtain ⟨hl,_,_,hv⟩ := sweep_ready hg hw 1 (L-1) he (by rwa [ea]) (by rwa [ea])
  refine (hl x).resolve_right fun hx => (not_lt_of_ge hx.1) ?_
  rcases sweep_ends g x with rfl | hm
  · exact ((lt_add_of_pos_right _ (cap_pos g 0)).trans_le hh).trans_le
      (run_grows (sweep_fits hw _ _) h 0)
  · exact hv x hm

end TetrominoDeposition.Ring

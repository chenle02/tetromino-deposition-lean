/-
Le Chen. Carrying the original maximum around the ring. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.SpreadTarget
public import TetrominoDeposition.Ring.Rise

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} {w : List (Letter L)}

def attempt (z : ZMod L) (i : ℕ) (a : Letter L) : Prop :=
  i < L-1 ∧ a.1 = z - ((i+1 : ℕ) : ZMod L) ∧ Cell.interacting a.2

def advance (z : ZMod L) (i : ℕ) (a : Letter L) : ℕ := by
  classical
  exact if attempt z i a then i+1 else i

def progress (z : ZMod L) (w : List (Letter L)) := w.foldl (advance z) 0

lemma progress_snoc (z : ZMod L) (w : List (Letter L)) (a : Letter L) :
    progress z (w ++ [a]) = advance z (progress z w) a := by
  simp [progress]

lemma progress_step (z : ZMod L) (i : ℕ) (a : Letter L) :
    advance z i a = i ∨ advance z i a = i+1 ∧ attempt z i a := by
  rw [advance]
  split
  · next h => exact .inr ⟨rfl,h⟩
  · exact .inl rfl

lemma progress_le (z : ZMod L) (w : List (Letter L)) : progress z w ≤ L-1 := by
  induction w using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton w a ih =>
    rw [progress_snoc]
    rcases progress_step z (progress z w) a with h|⟨h,hh⟩
    · exact h.trans_le ih
    · exact h.trans_le hh.1

lemma progress_mono (z : ZMod L) (w u : List (Letter L)) :
    progress z w ≤ progress z (w ++ u) := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u a ih =>
    rw [← List.append_assoc,progress_snoc]
    rcases progress_step z (progress z (w ++ u)) a with h|⟨h,_⟩
    · exact ih.trans_eq h.symm
    · exact (Nat.le_succ_of_le ih).trans_eq h.symm

lemma carried (hw : Fits w) (z : ZMod L) (h : Surface L) :
    ∀ i ≤ progress z w, h z ≤ run w h (z - (i : ZMod L)) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro i hi
    change i ≤ 0 at hi
    simp [Nat.eq_zero_of_le_zero hi,run]
  | append_singleton w a ih =>
    intro i hi
    obtain ⟨hu,ha⟩ := fits_snoc hw
    rw [run_snoc]
    by_cases old : i ≤ progress z w
    · exact (ih hu i old).trans (launch_grows ha _ _)
    rw [progress_snoc] at hi
    rcases progress_step z (progress z w) a with he|⟨he,_,hx,hg⟩
    · exact (old (hi.trans_eq he)).elim
    have ei : i = progress z w + 1 := by omega
    rw [ei,← hx]
    refine (ih hu (progress z w) le_rfl).trans ?_
    have ep : z - (progress z w : ZMod L) = a.1 + 1 := by
      rw [hx,Nat.cast_add,Nat.cast_one,← sub_sub,sub_add_cancel]
    rw [ep]
    exact anchor_nondec hg ha a.1 (run w h)

variable [NeZero L]

lemma carried_all (hw : Fits w) (z : ZMod L) (h : Surface L)
    (hd : L-1 ≤ progress z w) : h z ≤ low (run w h) := by
  refine Finset.le_inf' _ _ fun x _ => ?_
  have hb := (z-x).val_lt
  have he := carried hw z h (z-x).val (le_trans (by omega : (z-x).val ≤ L-1) hd)
  simpa only [ZMod.natCast_zmod_val,sub_sub_cancel] using he

end TetrominoDeposition.Ring

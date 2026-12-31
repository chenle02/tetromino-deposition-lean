/-
Le Chen. Closed intervals of layers, retaining both faces at each mesh time. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Lists
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

def meshLeft (a L : ℝ) (j : ℕ) := before (a+j*L)
def meshRight (a L : ℝ) (j : ℕ) := after (a+(↑(j+1:ℕ):ℝ)*L)

variable {a L T : ℝ} {j N : ℕ} {c : Layer}

lemma mesh_span (a L : ℝ) (j : ℕ) : time (meshRight a L j) - time (meshLeft a L j) = L := by
  change a+(↑(j+1:ℕ):ℝ)*L - (a+j*L) = L
  rw [Nat.cast_add,Nat.cast_one]
  ring

lemma mesh_faces (a : ℝ) (hL : 0 < L) (hT : N*L = T) (hj : j < N) :
    before a ≤ meshLeft a L j ∧ meshLeft a L j ≤ meshRight a L j ∧
      meshRight a L j ≤ after (a+T) := by
  have hu : a+(↑(j+1:ℕ):ℝ)*L ≤ a+T := by
    rw [← hT]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hL.le) a
  have hl : a ≤ a+(j:ℝ)*L := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le)
  refine ⟨?_,Prod.Lex.toLex_le_toLex.mpr (.inl ?_),?_⟩
  · rcases hl.eq_or_lt with e | e
    · unfold meshLeft
      exact (congrArg before e).le
    · exact Prod.Lex.toLex_le_toLex.mpr (.inl e)
  · exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self j)) hL) a
  · rcases hu.eq_or_lt with e | e
    · exact (congrArg after e).le
    · exact Prod.Lex.toLex_le_toLex.mpr (.inl e)

lemma mesh_cover (hN : 1 ≤ N) (hT : N*L = T) (hc : c ∈ Icc (before a) (after (a+T))) :
    ∃ j < N, c ∈ Icc (meshLeft a L j) (meshRight a L j) := by
  subst T
  induction N with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hN)
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨0,Nat.zero_lt_succ _,by simpa [meshLeft] using hc.1,hc.2⟩
    by_cases h : c ≤ after (a+(n:ℝ)*L)
    · obtain ⟨j,hj,hh⟩ := ih (Nat.one_le_iff_ne_zero.mpr hn) ⟨hc.1,h⟩
      exact ⟨j,Nat.lt_succ_of_lt hj,hh⟩
    · refine ⟨n,Nat.lt_succ_self _,?_,hc.2⟩
      refine le_trans ?_ (le_of_not_ge h)
      exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl,show (0:Fin 3) ≤ 2 by decide⟩)

end TetrominoDeposition.Shells.Diameter

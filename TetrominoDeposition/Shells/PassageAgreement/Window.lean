/-
Le Chen. Closed first right endpoint and open recursive right endpoints. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Cost

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.PassageAgreement

open Graphical

abbrev pre (t : Time) := before (-(t : ℝ))
abbrev post (t : Time) := after (-(t : ℝ))

/-- A physical time is available until its decision has been taken. -/
def window (a : Layer) (s : Time) := {r : Time | s < r ∧ a ≤ pre r}

variable {r s t : Time}

lemma pre_le_pre : pre t ≤ pre r ↔ r ≤ t := by
  rw [pre,pre,before,before,Prod.Lex.toLex_le_toLex]
  simp [le_iff_lt_or_eq,eq_comm]

lemma after_le_before {x y : ℝ} : after x ≤ before y ↔ x < y := by
  simp [after,before,Prod.Lex.toLex_le_toLex,show ¬ (2 : Fin 3) ≤ 0 by decide]

lemma post_le_pre : post t ≤ pre r ↔ r < t := by
  simp [post,pre,after_le_before]

lemma post_lt_post : post t < post r ↔ r < t := by
  simp [post,after,Prod.Lex.toLex_lt_toLex]

lemma pre_lt_post (t : Time) : pre t < post t :=
  Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,show (0:Fin 3) < 2 by decide⟩)

lemma pre_layer (t : Time) : IsLayer none (pre t) := .inl rfl
lemma post_layer (t : Time) : IsLayer none (post t) := .inr (.inl rfl)

lemma window_pre (t s : Time) : window (pre t) s = Ioc s t := by
  ext r
  exact and_congr_right' pre_le_pre

lemma window_post (t s : Time) : window (post t) s = Ioo s t := by
  ext r
  exact and_congr_right' post_le_pre

end TetrominoDeposition.Shells.PassageAgreement

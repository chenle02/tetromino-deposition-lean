/-
Le Chen. A translation keeps both faces in their order. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.PanelShiftTarget
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.PanelShift

open Cell (AxisZ)
open Diameter (panel)

def slide (r : ℝ) (c : Layer) : Layer := toLex (time c + r, (ofLex c).2)

lemma slide_before (r x : ℝ) : slide r (before x) = before (x+r) := rfl

lemma slide_after (r x : ℝ) : slide r (after x) = after (x+r) := rfl

lemma slide_undo (r : ℝ) (x : Layer) : slide r (slide (-r) x) = x := by
  simp [slide,time]

lemma slide_strict (r : ℝ) : StrictMono (slide r) := by
  intro x y h
  apply Prod.Lex.toLex_lt_toLex.mpr
  change toLex (ofLex x) < toLex (ofLex y) at h
  rcases Prod.Lex.toLex_lt_toLex.mp h with h | ⟨h,hs⟩
  · exact .inl (add_lt_add_left h _)
  · exact .inr ⟨congrArg (· + r) h,hs⟩

lemma slide_le {r : ℝ} {x y : Layer} : slide r x ≤ slide r y ↔ x ≤ y :=
  (slide_strict r).le_iff_le

lemma window {a t x : ℝ} (h : before a ≤ before x) (k : after x ≤ before (a+t)) :
    x-a ∈ Ico 0 t := by
  have ha : a ≤ x := Prod.Lex.monotone_fst _ _ h
  have hx : x < a+t := by
    rcases Prod.Lex.toLex_le_toLex.mp k with h' | ⟨_,h'⟩
    · exact h'
    · exact absurd h' (show ¬ (2 : Fin 3) ≤ 0 by decide)
  exact ⟨sub_nonneg.mpr ha,by linarith⟩

end TetrominoDeposition.Shells.PanelShift

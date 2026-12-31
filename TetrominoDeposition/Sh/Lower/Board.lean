/-
Le Chen. Identify the two finite-word computations on a sufficiently large box with
the square-anchor values on the line. Book, Chapter 20 (C2 of P:sh-contacts).
-/
module

public import TetrominoDeposition.Sh.MoveSearchTarget
public import TetrominoDeposition.Sh.Contacts.Prefix
public import TetrominoDeposition.Sh.Scores
public import TetrominoDeposition.Cell.IncrementLine
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter

namespace TetrominoDeposition.Sh.Lower

open Graphical
open Cell.Competition (schedule letters evaluates evaluates_unique board_unique)

variable {n : Counts} {s t : Time}

/-- Every real initial profile tests the same priced arrival board.
The unavailable inputs have value bottom. -/
lemma board_value (hn : good n) (hst : s ≤ t) (y : ℤ) (a : ℝ) (h : Profile ℝ) :
    evaluates (fun i => best 1 n full s t i y + (a : WithBot ℝ)) h
      (a + run 1 n full s h t y) := by
  have g := run_max (ρ := 1) (b := full) (s := s) (t := t) (y := y) hn h
  have cell {x : ℤ} {q : ℝ} (hq : best 1 n full s t x y = ↑q) :
      best 1 n full s t x y + (a : WithBot ℝ) + (h x : WithBot ℝ) =
        ((a + (h x + q) : ℝ) : WithBot ℝ) := by
    rw [hq, ← WithBot.coe_add, ← WithBot.coe_add]
    exact congrArg _ (by ring)
  constructor
  · obtain ⟨x,v,cs,hcs,he⟩ := g.1
    have hx : best 1 n full s t x y = ↑v := by
      refine (best_coe hn hst).mpr ⟨⟨cs,hcs⟩,?_⟩
      rintro q ⟨l,hl⟩
      exact le_of_add_le_add_left ((g.2 ⟨x,q,l,hl,rfl⟩).trans he.le)
    exact ⟨x,(cell hx).trans (by rw [he])⟩
  · rintro _ ⟨x,rfl⟩
    change best 1 n full s t x y + (a : WithBot ℝ) + (h x : WithBot ℝ) ≤ _
    by_cases hb : best 1 n full s t x y = ⊥
    · simp [hb]
    obtain ⟨q,hq,cs,hcs⟩ := optimal hn hst hb
    rw [cell hq, WithBot.coe_le_coe]
    exact add_le_add le_rfl (g.2 ⟨x,q,cs,hcs,rfl⟩)

/-- A single large-box threshold suffices for the whole board. -/
lemma board_eventually (hd : MoveDuality) (hn : good n) (hst : s ≤ t) (y : ℤ) (a : ℝ) :
    ∀ᶠ Λ : Finset ℤ in atTop, ∀ J, schedule n Λ s t J →
      MoveSearch.search 1 y a (letters full J) =
        fun i => best 1 n full s t i y + (a : WithBot ℝ) := by
  filter_upwards [(hd.2 1 ⟨zero_le_one, le_rfl⟩ n hn s t hst).2 y] with Λ hΛ
  intro J hJ
  exact board_unique fun h => ⟨_,hΛ J hJ full h a,board_value hn hst y a h⟩

/-- The unpriced continuation is the forward fold of the earlier word. -/
lemma fold_eventually (hd : MoveDuality) (hn : good n) (t : Time) (y : ℤ) :
    ∀ᶠ Λ : Finset ℤ in atTop, ∀ J, schedule n Λ 0 t J →
      (letters full J).foldr (MoveSearch.readRow 1) (fun j => 0 * (j:ℝ)) y =
        Contacts.continuation n t y := by
  filter_upwards [(hd.2 1 ⟨zero_le_one, le_rfl⟩ n hn 0 t bot_le).2 y] with Λ hΛ
  intro J hJ
  have h := evaluates_unique (hd.1 1 (letters full J) y 0 0) (hΛ J hJ full 0 0)
  have he : (fun j : ℤ => 0 * (j:ℝ)) = (0 : Profile ℝ) := by
    funext j; exact zero_mul _
  rw [he, Contacts.continuation_eq_run scoreMaxima hn]
  exact add_left_cancel h

end TetrominoDeposition.Sh.Lower

/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ Prefix.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.IntegerDefs

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

variable {n n' : Counts} {s t : Time}

/-- The free score after the cut, including a launch at the cut. -/
def continuation (n : Counts) (s : Time) (i : ℤ) : ℝ :=
  score (3/4) n full i (Cell.initialWindow s) .output 0

lemma continuation_eq_run (hs : ScoreMaxima) (hn : good n) (t : Time) :
    continuation n t = run (3/4) n full 0 0 t := by
  funext i
  have h := (hs (3/4) (by constructor <;> norm_num) n hn full i (Cell.initialWindow t) 0).1
  simpa only [continuation, Cell.initialWindow, zero_mul, sub_zero,
    show (fun _ : ℤ => (0 : ℝ)) = (0 : Profile ℝ) from rfl] using h.symm

/-- A route ending at a fixed site has at most its best reward, with the
same move reward as in the score. -/
lemma move_le_best (hp : PathMaxima) (hn : good n) (hst : s ≤ t)
    {x y : ℤ} {cs : List ℤ} {v : ℝ} (h : moves (3/4) n full s y (Ioc s t) cs x v) :
    (v : WithBot ℝ) ≤ best (3/4) n full s t x y := by
  have hx := ((hp (3/4) (by constructor <;> norm_num)).2 n hn full).2 s t hst y
  have hv : v ∈ valuesAt (3/4) n full s t x y := ⟨cs, h⟩
  have hh := hx.2.2.1 x
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp
    (mt hh.1.mp (Set.ne_empty_iff_nonempty.mpr ⟨v, hv⟩))
  rw [← ha, WithBot.coe_le_coe]
  exact ((hh.2.1 a).mp ha.symm).2 hv

/-- The optimum at y splits as the greatest sum of an arrival and the
free score at its endpoint. Both times may coincide. -/
lemma continuation_cut (hp : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hst : s ≤ t) (y : ℤ) :
    IsGreatest (range fun i => best (3/4) n full s t i y + (continuation n s i : WithBot ℝ))
      (continuation n t y : WithBot ℝ) := by
  have H := (hp (3/4) (by constructor <;> norm_num)).2 n hn full
  have ht : continuation n t y = run (3/4) n full s (continuation n s) t y := by
    rw [continuation_eq_run hs hn t, continuation_eq_run hs hn s]
    exact congrFun (H.1.2.1 0 s t bot_le hst 0) y
  have G := H.2 s t hst y
  have hmax := G.2.2.2 (continuation n s)
  rw [← ht] at hmax
  have upper (i : ℤ) :
      best (3/4) n full s t i y + (continuation n s i : WithBot ℝ) ≤ ↑(continuation n t y) := by
    by_cases e : best (3/4) n full s t i y = ⊥
    · rw [e, WithBot.bot_add]
      exact bot_le
    obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp e
    obtain ⟨cs, hcs⟩ := (((G.2.2.1 i).2.1 a).mp ha.symm).1
    rw [← ha, ← WithBot.coe_add, WithBot.coe_le_coe, add_comm]
    exact hmax.2 ⟨i, a, cs, hcs, rfl⟩
  refine ⟨?_, by rintro _ ⟨i, rfl⟩; exact upper i⟩
  obtain ⟨i, a, cs, hcs, he⟩ := hmax.1
  refine ⟨i, le_antisymm (upper i) ?_⟩
  rw [he, add_comm, WithBot.coe_add]
  exact add_le_add_left (move_le_best hp hn hst hcs) _

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

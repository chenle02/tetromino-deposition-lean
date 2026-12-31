/-
Le Chen. A compatible chain of reward-one maximizing cuts. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Prefix
public import TetrominoDeposition.Sh.Scores

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Duration

open Graphical
open Contacts (continuation_cut continuation_eq_run)

variable {n : Counts} {s t : Time} {u : ℕ → Time} {k : ℕ}

/-- At any fixed cut, including either boundary, the entire difference
of flat heights is attained by the passage from some input site. -/
lemma group_cut (hn : good n) (hst : s ≤ t) (y : ℤ) :
    ∃ x : ℤ, best 1 n full s t x y =
      ↑(run 1 n full 0 0 t y - run 1 n full 0 0 s x) := by
  obtain ⟨x,hx⟩ := (continuation_cut pathMaxima scoreMaxima hn hst y).1
  change best 1 n full s t x y + (Contacts.continuation n s x : WithBot ℝ) =
    ↑(Contacts.continuation n t y) at hx
  rw [continuation_eq_run scoreMaxima hn s, continuation_eq_run scoreMaxima hn t] at hx
  have hne : best 1 n full s t x y ≠ ⊥ := by
    intro e
    rw [e, WithBot.bot_add] at hx
    exact WithBot.bot_ne_coe hx
  obtain ⟨q,hq⟩ := WithBot.ne_bot_iff_exists.mp hne
  rw [← hq, ← WithBot.coe_add, WithBot.coe_inj] at hx
  exact ⟨x, by rw [← hq, WithBot.coe_inj, eq_sub_iff_add_eq]; exact hx⟩

/-- Index the group by increasing physical time. A launch exactly on a
cut belongs to the interval ending there. -/
lemma group_chain (hn : good n) (hu : ∀ j < k, u j ≤ u (j+1)) (y : ℤ) :
    ∃ z : ℕ → ℤ, z k = y ∧ ∀ j < k,
      best 1 n full (u j) (u (j+1)) (z j) (z (j+1)) =
        ↑(run 1 n full 0 0 (u (j+1)) (z (j+1)) - run 1 n full 0 0 (u j) (z j)) := by
  induction k generalizing y with
  | zero => exact ⟨fun _ => y, rfl, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := group_cut hn (hu k k.lt_succ_self) y
    obtain ⟨z,hz,hstep⟩ := ih (fun j hj => hu j (Nat.lt_succ_of_lt hj)) x
    refine ⟨fun j => if j = k+1 then y else z j, ite_eq_left rfl, ?_⟩
    intro j hj
    by_cases hjk : j = k
    · subst j
      simpa only [ite_true, ite_eq_right (Nat.ne_of_lt k.lt_succ_self), hz] using hx
    · have hlt : j < k := by omega
      simpa only [ite_eq_right (Nat.ne_of_lt hj), ite_eq_right (Nat.ne_of_lt
        (Nat.succ_lt_succ hlt))] using hstep j hlt

end TetrominoDeposition.Sh.Duration

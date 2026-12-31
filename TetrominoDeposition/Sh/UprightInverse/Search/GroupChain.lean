/-
Le Chen. I9c, strict doubling. Book, Chapter 20. Adapted from SQ1 Q11,
Sh/Duration/GroupChain.lean.
-/
module

public import TetrominoDeposition.Sh.UprightScales.Ordered
public import TetrominoDeposition.Sh.Scores

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical

variable {n : Counts} {s t : Time} {u : ℕ → Time} {k : ℕ}

/-- At any fixed cut, including either boundary, the entire difference
of flat heights is attained by the passage from some input site. -/
lemma group_cut (hn : good n) (hst : s ≤ t) (y : ℤ) :
    ∃ x : ℤ, best (3/4) n full s t x y =
      ↑(run (3/4) n full 0 0 t y - run (3/4) n full 0 0 s x) := by
  have H := (pathMaxima (3/4) (by constructor <;> norm_num)).2 n hn full
  have ht : run (3/4) n full 0 0 t y = run (3/4) n full s (run (3/4) n full 0 0 s) t y :=
    congrFun (H.1.2.1 0 s t bot_le hst 0) y
  obtain ⟨x,q,hq,heq⟩ := (UprightScales.run_best (3/4) full hn hst
    (run (3/4) n full 0 0 s) y).2
  refine ⟨x,?_⟩
  rw [ht, heq, add_sub_cancel_left]
  exact hq

/-- Index the group by increasing physical time. A launch exactly on a
cut belongs to the interval ending there. -/
lemma group_chain (hn : good n) (hu : ∀ j < k, u j ≤ u (j+1)) (y : ℤ) :
    ∃ z : ℕ → ℤ, z k = y ∧ ∀ j < k,
      best (3/4) n full (u j) (u (j+1)) (z j) (z (j+1)) =
        ↑(run (3/4) n full 0 0 (u (j+1)) (z (j+1)) - run (3/4) n full 0 0 (u j) (z j)) := by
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

end TetrominoDeposition.Sh.Upright.Inverse.Search

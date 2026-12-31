/-
Le Chen. T:sh-order. Free paths at both faces of a physical clock. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Order
public import TetrominoDeposition.Sh.Anchor.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Contacts

open Graphical Shells
open Anchor (pre post path pay)

variable {n : Counts} {s t : Time} {p : History}

/-- The free optimum is attained by an ordinary history starting before
the decision at s. This includes the empty window s = 0. -/
lemma continuation_path (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (s : Time) (i : ℤ) :
    ∃ p, path n (pre s) (pre 0) p ∧ p.start = i ∧ pay p = continuation n s i := by
  have H := (((hp 1 ⟨zero_le_one, le_rfl⟩).2 n hn full).2 0 s bot_le i).2.2.2 (0 : Profile ℝ)
  obtain ⟨x,v,cs,hcs,hv⟩ := H.1
  obtain ⟨q,hq,hi,_,_,he⟩ := (Anchor.moves_iff hn bot_le).mp hcs
  refine ⟨q,hq,hi,?_⟩
  rw [continuation_eq_run hs hn s, hv]
  change pay q = (0 : ℝ) + v
  rw [zero_add, he]

lemma pay_le_continuation (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hq : path n (pre s) (pre 0) p) : pay p ≤ continuation n s p.start := by
  have H := (((hp 1 ⟨zero_le_one, le_rfl⟩).2 n hn full).2 0 s bot_le p.start).2.2.2
    (0 : Profile ℝ)
  rw [continuation_eq_run hs hn s]
  exact H.2 ⟨p.finish, pay p, p.word, (Anchor.moves_iff hn bot_le).mpr
    ⟨p,hq,rfl,rfl,rfl,rfl⟩, (zero_add _).symm⟩

/-- The diagonal term of the cut formula is the strategy that stays at i. -/
lemma continuation_mono (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hst : s ≤ t) (i : ℤ) : continuation n s i ≤ continuation n t i := by
  have hw := (((hp 1 ⟨zero_le_one, le_rfl⟩).2 n hn full).2 s t hst i).2.1
  apply WithBot.coe_le_coe.mp
  rw [← zero_add (↑(continuation n s i) : WithBot ℝ)]
  exact (add_le_add_left hw _).trans ((continuation_cut hp hs hn hst i).2 (mem_range_self i))

/-- A pre-to-post stay is forced to be a paid decision when the site rings.
Either way its reward is nonnegative. -/
lemma post_pay_le_continuation (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hq : path n (post s) (pre 0) p) : pay p ≤ continuation n s p.start := by
  have inst : (p.start,if ring n p.start s then (1 : ℝ) else 0) ∈
      {w | ∃ q, path n (pre s) (post s) q ∧ q.start = p.start ∧ w = (q.finish,pay q)} := by
    rw [Anchor.instant hn.1]
    split <;> simp
  obtain ⟨q,hpath,hstart,he⟩ := inst
  have hf : q.finish = p.start := congrArg Prod.fst he.symm
  have h := pay_le_continuation hp hs hn (Anchor.glue hpath hq hf).1
  rw [Anchor.pay_join, show (q.join p).start = q.start from rfl, hstart] at h
  have hz : 0 ≤ pay q := Nat.cast_nonneg q.steps.length
  exact (le_add_of_nonneg_left hz).trans h

/-- Charge a path ending at the cut together with its free continuation. -/
lemma pay_add_continuation_le (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hq : path n (pre t) (pre s) p) :
    pay p + continuation n s p.finish ≤ continuation n t p.start := by
  obtain ⟨q,hpath,hstart,he⟩ := continuation_path hp hs hn s p.finish
  have h := pay_le_continuation hp hs hn (Anchor.glue hq hpath hstart.symm).1
  rw [Anchor.pay_join, he] at h
  exact h

end TetrominoDeposition.Sh.Contacts

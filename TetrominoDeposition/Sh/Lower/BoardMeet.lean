/-
Le Chen. The common-site criterion for a meeting. The later words end at that site and
the same earlier word is used for both. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorLowerTarget
public import TetrominoDeposition.Sh.Contacts.Prefix
public import TetrominoDeposition.Sh.Scores
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Lower

open Graphical Contacts

variable {n : Counts} {s t : Time} {x z y : ℤ} {v a : ℝ} {p w : List ℤ}

private lemma tight (hn : good n) (hst : s ≤ t)
    (hp : moves 1 n full 0 z (Ioc 0 s) p x v)
    (hw : moves 1 n full s y (Ioc s t) w z a)
    (he : v + a = continuation n t y) :
    best 1 n full s t z y + (continuation n s z : WithBot ℝ) = ↑(continuation n t y) := by
  have hv : v ≤ continuation n s z := by
    rw [continuation_eq_run scoreMaxima hn]
    exact (run_max hn (0 : Profile ℝ)).2 ⟨x,v,p,hp,(zero_add _).symm⟩
  apply le_antisymm ((continuation_cut pathMaxima scoreMaxima hn hst y).2 ⟨z,rfl⟩)
  rw [← he, add_comm v, WithBot.coe_add]
  exact add_le_add (move_le_best pathMaxima hn hst hw) (WithBot.coe_le_coe.mpr hv)

private lemma leg (hn : good n) (hst : s ≤ t)
    (he : best 1 n full s t z y + (continuation n s z : WithBot ℝ) = ↑(continuation n t y)) :
    ∃ w a, moves 1 n full s y (Ioc s t) w z a ∧
      continuation n s z + a = continuation n t y := by
  have hb : best 1 n full s t z y ≠ ⊥ := by
    intro e
    rw [e, WithBot.bot_add] at he
    exact WithBot.bot_ne_coe he
  obtain ⟨q,hq,cs,hcs⟩ := optimal hn hst hb
  rw [hq, ← WithBot.coe_add] at he
  exact ⟨cs,q,hcs,(add_comm _ _).trans (WithBot.coe_injective he)⟩

lemma half_le_time (t : Time) : t/2 ≤ t := by
  rw [← NNReal.coe_le_coe]
  push_cast
  linarith [NNReal.coe_nonneg t]

/-- The lower endpoint of each later leg is open. A ring exactly
at the cut is included once in the common earlier word. -/
lemma anchorMeet_iff {Ω : Type*} {N : Ω → Counts} {ω : Ω}
    (hn : good (N ω)) (t : Time) (m : ℕ) :
    anchorMeet N t m ω ↔ ∃ z : ℤ,
      best 1 (N ω) full (t/2) t z 0 + (continuation (N ω) (t/2) z : WithBot ℝ) =
        ↑(anchorScore N t 0 0 ω) ∧
      best 1 (N ω) full (t/2) t z m + (continuation (N ω) (t/2) z : WithBot ℝ) =
        ↑(anchorScore N t 0 m ω) := by
  have hst := half_le_time t
  constructor
  · rintro ⟨z,x,p,l,r,v,a,b,hp,hl,hr,he,hf⟩
    exact ⟨z,tight hn hst hp hl he,tight hn hst hp hr hf⟩
  · rintro ⟨z,hl,hr⟩
    obtain ⟨l,a,hla,he⟩ := leg (z := z) (y := 0) hn hst hl
    obtain ⟨r,b,hrb,hf⟩ := leg (z := z) (y := (m:ℤ)) hn hst hr
    obtain ⟨x,v,p,hp,hv⟩ := (run_max (ρ := 1) (b := full) (s := 0) (t := t/2)
      (y := z) hn (0 : Profile ℝ)).1
    have h : continuation (N ω) (t/2) z = v := by
      rw [continuation_eq_run scoreMaxima hn, hv, Pi.zero_apply, zero_add]
    rw [h] at he hf
    exact ⟨z,x,p,l,r,v,a,b,hp,hla,hrb,he,hf⟩

end TetrominoDeposition.Sh.Lower

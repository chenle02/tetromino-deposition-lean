/-
Le Chen. A launch lets both neighbours use the same gain. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.ShortClock
public import TetrominoDeposition.Sh.Contacts.UpperBest

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Contacts

open Graphical Shells
open Anchor (pre post path pay)

variable {m n : Counts} {t₀ r s t : Time} {A B : Sources} {k a : ℤ} {M h d C : ℝ}

/-- At this launch the optimal path from k makes no decision, by
noncoincidence. Enter its suffix from k+1, collecting one unit. -/
lemma continuation_at_launch (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hr : ring n (k+1) r) :
    1 + continuation n r k ≤ continuation n r (k+1) := by
  have quiet : ¬ring n k r := by
    have e := ((hn.1 (k+1)).2.2.2.2 r hr).2 k (by omega)
    exact fun h => h.2.ne e.symm
  obtain ⟨p,hp',hk,hval⟩ := continuation_path hp hs hn r k
  have L : IsLayer none (post r) := .inr (.inl rfl)
  have I : post r ∈ Icc (pre r) (pre 0) :=
    ⟨Anchor.pre_le_post r, Prod.Lex.toLex_le_toLex.mpr (.inl (neg_lt_neg hr.1))⟩
  obtain ⟨hl,htail,hfin,hbeg,_⟩ := Anchor.cut_path hp' L I
  have hstay := Anchor.instant_only hn.1 hl
  rw [hbeg,hk,ite_eq_right quiet] at hstay
  have hsplit := Anchor.pay_split hp' (Anchor.on_path hp' L I)
  rw [hval,hstay.2,zero_add] at hsplit
  have hstep : (k,(1 : ℝ)) ∈ {w | ∃ q, path n (pre r) (post r) q ∧
      q.start = k+1 ∧ w = (q.finish,pay q)} := by
    rw [Anchor.instant hn.1, ite_eq_left hr]
    change |k-(k+1)| ≤ 1 ∧ (1 : ℝ) = 1
    exact ⟨abs_le.mpr (by omega),rfl⟩
  obtain ⟨q,hq,hstart,he⟩ := hstep
  have hqf : q.finish = k := congrArg Prod.fst he.symm
  have hqp : pay q = 1 := congrArg Prod.snd he.symm
  have join : q.finish = (p.restrict (post r) (pre 0)).start :=
    hqf.trans (hstay.1.symm.trans hfin)
  have hu := pay_le_continuation hp hs hn (Anchor.glue hq htail join).1
  have hj : (q.join (p.restrict (post r) (pre 0))).start = k+1 := hstart
  rwa [hj, Anchor.pay_join, hqp, ← hsplit] at hu

lemma continuation_mobile (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hr : ∃ r ∈ Ioc t₀ s, ring n (k+1) r) :
    continuation n t₀ k ≤ continuation n s (k+1) := by
  obtain ⟨r,hr,he⟩ := hr
  exact (continuation_mono hp hs hn hr.1.le k).trans
    ((le_add_of_nonneg_left zero_le_one).trans
      ((continuation_at_launch hp hs hn he).trans (continuation_mono hp hs hn hr.2 _)))

/-- The gain is required at k alone, at the earlier physical time t₀.
The tolerance and the cost of waiting are paid once. -/
lemma SamePrefix.mobile_raise (e : SamePrefix m n s t)
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hr : ∃ r ∈ Ioc t₀ s, ring n (k+1) r)
    (hop : opposite (priced m t s A B a k) (priced m t s A B a (k+1)))
    (hi : ((M-h : ℝ) : WithBot ℝ) ≤ total m t s A B a k)
    (hj : ((M-h : ℝ) : WithBot ℝ) ≤ total m t s A B a (k+1))
    (old₀ : continuation m s k ≤ continuation m t₀ k + C*h)
    (old₁ : continuation m s (k+1) ≤ continuation m t₀ k + C*h)
    (gain : continuation m t₀ k + (h+d+C*h) ≤ continuation n t₀ k) :
    Both n t s A B a (M+d) := by
  have hmov := continuation_mobile hp hs hn hr
  obtain ⟨_,hr',_⟩ := hr
  have hwait := continuation_mono hp hs hn (hr'.1.le.trans hr'.2) k
  exact e.both_raise hop hi hj (by linarith only [old₀,gain,hwait])
    (by linarith only [old₁,gain,hmov])

lemma Contact.mobile (e : Contact m t s A B a h) (hp : PathMaxima) (hs : ScoreMaxima)
    (hm : good m) (hn : good n) (hst : s ≤ t) (hAB : Separated A B)
    (preEq : SamePrefix m n s t)
    (step : ∀ k : ℤ, opposite (priced m t s A B a k) (priced m t s A B a (k+1)) →
      (∃ r ∈ Ioc t₀ s, ring n (k+1) r) ∧
      continuation m s k ≤ continuation m t₀ k + C*h ∧
      continuation m s (k+1) ≤ continuation m t₀ k + C*h ∧
      continuation m t₀ k + (h+d+C*h) ≤ continuation n t₀ k) :
    Both n t s A B a (jointBest m t A B a+d) := by
  obtain ⟨i,hop,hi,hj⟩ := e.adjacent hp hs hm hst hAB.1 hAB.2.1
  obtain ⟨hr,h₀,h₁,hgain⟩ := step i hop
  exact preEq.mobile_raise hp hs hn hr hop hi hj h₀ h₁ hgain

end TetrominoDeposition.Sh.Contacts

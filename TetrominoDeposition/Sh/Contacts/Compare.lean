/-
Le Chen. T:sh-order. A point connection or a wait replaces the affected portion.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Wait
public import TetrominoDeposition.Sh.Contacts.Slab

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

open Shells
open Anchor (pre post path pay used)
open AnchorTest (band connected inside fast)

variable {n m : Counts} {t s u ℓ : Time} {p : History} {i : ℤ} {w v b h ε C : ℝ}

/-- At the beginning and the end of the portion, read both faces of
the corresponding instant. This permits x = y. -/
lemma Portion.inside (P : Portion n m u (u+ℓ) t s i w p) :
    AnchorTest.inside u ℓ (pre P.x) (post P.y) := by
  have l := Anchor.span_instant P.x
  have r := Anchor.span_instant P.y
  have d : -(P.y : ℝ) < -(u : ℝ) := neg_lt_neg P.du
  exact ⟨⟨l.1,r.2.1,(pre_lt_post_of_le P.xy).le,Anchor.post_zero _⟩,
    (Anchor.span_pre P.dv).2.2.1,Prod.Lex.toLex_le_toLex.mpr (.inl d)⟩

/-- Control the short wait by the spatial test at the end of the
changed portion. In particular the test concerns the old field alone. -/
lemma Portion.compare (P : Portion n m u (u+ℓ) t s i w p)
    (hp : PathMaxima) (hs : ScoreMaxima) (hm : good m) (hv : 0 ≤ v)
    (err : ε * ℓ ≤ 0.001 * b * ℓ ∧
      v * (ε * ℓ) + (2 * w + 2 + h) ≤ 0.001 * b * ℓ)
    (conn : connected m v u ℓ i (w+1) ε C)
    (space : ∀ y ∈ Ioc u (u+ℓ), ∀ j ∈ band i (w+1), ∀ k ∈ band i (w+1),
      |continuation m y j - continuation m y k| ≤ |(j : ℝ) - k| + h) :
    pay p + continuation m s p.finish ≤ continuation m t p.start +
      (pay P.middle - v * (time (post P.y) - time (pre P.x)) + 0.001 * b * ℓ) := by
  have hleft : P.middle.start ∈ band i (w+1) :=
    (show |(P.middle.start : ℝ) - i| ≤ w from P.small).trans (le_add_of_nonneg_right zero_le_one)
  refine slab_comparison hv err (P := pay P.left) (T := pay P.right + continuation m s p.finish)
    (by rw [P.sum]; linarith only) ?_ ?_
  · intro hd
    obtain ⟨q,hq,hl,hr,_,hvq⟩ := conn _ hleft _ P.close _ _ P.inside hd
    refine ⟨pay q,hvq,?_⟩
    obtain ⟨hq',hf,_,_⟩ := Anchor.glue P.lpath hq (P.mid.trans hl.symm)
    obtain ⟨hz,hf',_,_⟩ := Anchor.glue hq' P.rpath (hf.trans (hr.trans P.last))
    have hw := pay_add_continuation_le hp hs hm hz
    rw [Anchor.pay_join,Anchor.pay_join,hf',P.fin,show ((P.left.join q).join P.right).start =
      p.start from P.beg] at hw
    linarith only [hw]
  · intro _
    have hr := post_add_continuation_le hp hs hm P.rpath
    rw [P.fin, ← P.last] at hr
    have ht := slab_endpoint_cost hleft P.close
      (space P.y ⟨P.du,P.xy.trans P.dv⟩ _ P.close _ hleft)
    have hl := pay_add_continuation_le hp hs hm P.lpath
    rw [P.mid,P.beg] at hl
    exact ⟨continuation m P.y P.middle.start,hr.trans ht,
      (add_le_add_right (continuation_mono hp hs hm P.xy _) _).trans hl⟩

/-- A large improvement forces a fast portion. Both the start band and
the keys are those in the single and double exclusion tests. -/
lemma Change.bound_or_fast (ch : Change n m u (u+ℓ) i w)
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m) (hst : s ≤ t)
    (hsu : s ≤ u) (hx : path n (pre t) (pre s) p) (hv : 0 ≤ v)
    (err : ε * ℓ ≤ 0.001 * b * ℓ ∧
      v * (ε * ℓ) + (2 * w + 2 + h) ≤ 0.001 * b * ℓ)
    (conn : connected m v u ℓ i (w+1) ε C)
    (space : ∀ y ∈ Ioc u (u+ℓ), ∀ j ∈ band i (w+1), ∀ k ∈ band i (w+1),
      |continuation m y j - continuation m y k| ≤ |(j : ℝ) - k| + h)
    {g : ℝ} (hg : 0 ≤ g + 0.001 * b * ℓ) :
    pay p + continuation n s p.finish ≤ continuation m t p.start + (g + 0.001 * b * ℓ) ∨
      ∃ r, used n r ⊆ used n p ∧ fast n v u ℓ i w g r := by
  rw [continuation_eq_below hp hs hn hm ch hsu]
  rcases ch.portion hn.1 hm.1 hst hx with hh | hportion
  · exact .inl ((pay_add_continuation_le hp hs hm hh).trans (le_add_of_nonneg_right hg))
  obtain ⟨P⟩ := hportion
  rcases le_or_gt (v * (time (post P.y) - time (pre P.x)) + g) (pay P.middle) with hq|hq
  · exact .inr ⟨P.middle,P.keys,_,_,P.inside,P.inner,P.small,hq⟩
  · exact .inl ((P.compare hp hs hm hv err conn space).trans
      (by linarith only [hq]))

end TetrominoDeposition.Sh.Contacts

/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ UpperBest, Slab,
Compare, Exclusions.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.Maxima
public import TetrominoDeposition.Sh.UprightContacts.Core.Redraw
public import TetrominoDeposition.Sh.UprightContacts.IntegerDefs
public import Mathlib.Tactic.Linarith
public import TetrominoDeposition.Sh.UprightContacts.Core.Affected
public import TetrominoDeposition.Sh.UprightContacts.Core.KeyDisjoint

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open Set

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

variable {n m : Counts} {s t : Time} {A B : Sources} {a : ℤ} {h d : ℝ}

lemma offer_le_classBest (m : Counts) (t : Time) {x : ℤ × ℝ} (hx : x ∈ A) :
    continuation m t x.1 + x.2 ≤ classBest m t A := by
  have ha : A.toFinset.Nonempty := ⟨x,List.mem_toFinset.mpr hx⟩
  let f := fun z : ℤ × ℝ => continuation m t z.1 + z.2
  have top : classBest m t A = A.toFinset.sup' ha f := dite_eq_left ha
  rw [top]
  exact Finset.le_sup' f (List.mem_toFinset.mpr hx)

lemma left_le_jointBest (m : Counts) (t : Time) (B : Sources) (a : ℤ)
    {x : ℤ × ℝ} (hx : x ∈ A) :
    continuation m t x.1 + x.2 ≤ jointBest m t A B a :=
  (offer_le_classBest m t hx).trans (le_max_left _ _)

lemma right_le_jointBest (m : Counts) (t : Time) (A : Sources) (a : ℤ)
    {x : ℤ × ℝ} (hx : x ∈ B) :
    continuation m t x.1 + x.2 + a ≤ jointBest m t A B a :=
  (add_le_add_left (offer_le_classBest m t hx) (a : ℝ)).trans (le_max_right _ _)

/-- Taking the two separate maxima keeps the same allowance d. -/
lemma jointBest_le (hAB : Separated A B)
    (hd : ∀ i, continuation n t i ≤ continuation m t i + d) (a : ℤ) :
    jointBest n t A B a ≤ jointBest m t A B a + d := by
  have upper (C : Sources) (hC : C ≠ []) : classBest n t C ≤ classBest m t C + d := by
    have hc := (List.toFinset_nonempty_iff C).mpr hC
    let f := fun z : ℤ × ℝ => continuation n t z.1 + z.2
    have top : classBest n t C = C.toFinset.sup' hc f := dite_eq_left hc
    obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup' hc f
    rw [top, he]
    dsimp only [f]
    linarith only [hd x.1, offer_le_classBest m t (List.mem_toFinset.mp hx)]
  unfold jointBest
  refine max_le ?_ ?_
  · exact (upper A hAB.1).trans (add_le_add_left (le_max_left _ _) d)
  · linarith only [upper B hAB.2.1, le_max_right (classBest m t A) (classBest m t B + a)]

/-- Both sites of the same contact meet the threshold from the global maximum. -/
lemma Contact.adjacent (e : Contact n t s A B a h) (hp : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hst : s ≤ t) (hA : A ≠ []) (hB : B ≠ []) :
    ∃ i : ℤ, opposite (priced n t s A B a i) (priced n t s A B a (i+1)) ∧
      ((jointBest n t A B a - h : ℝ) : WithBot ℝ) ≤ total n t s A B a i ∧
      ((jointBest n t A B a - h : ℝ) : WithBot ℝ) ≤ total n t s A B a (i+1) := by
  obtain ⟨i,hi,hv⟩ := e
  obtain ⟨k,hk⟩ := (jointBest_cut hp hs hn hst hA hB a).1
  have lower (j : ℤ) (hj : total n t s A B a k ≤ total n t s A B a j + (h : WithBot ℝ)) :
      ((jointBest n t A B a - h : ℝ) : WithBot ℝ) ≤ total n t s A B a j := by
    rw [hk] at hj
    apply (WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := h))).mp
    rwa [← WithBot.coe_add, sub_add_cancel]
  exact ⟨i,hi,lower i (hv k).1,lower _ (hv k).2⟩

/-- A gain of h + d in the two continuations pays the original tolerance
and raises the qualifying level by d. The price and both labels are fixed. -/
lemma SamePrefix.both_raise (e : SamePrefix n m s t) {i : ℤ} {M : ℝ}
    (hop : opposite (priced n t s A B a i) (priced n t s A B a (i+1)))
    (hi : ((M-h : ℝ) : WithBot ℝ) ≤ total n t s A B a i)
    (hj : ((M-h : ℝ) : WithBot ℝ) ≤ total n t s A B a (i+1))
    (ui : continuation n s i + (h+d) ≤ continuation m s i)
    (uj : continuation n s (i+1) + (h+d) ≤ continuation m s (i+1)) :
    Both m t s A B a (M+d) := by
  have step (z : ℤ) (hz : ((M-h : ℝ) : WithBot ℝ) ≤ total n t s A B a z)
      (uz : continuation n s z + (h+d) ≤ continuation m s z) :
      ((M+d : ℝ) : WithBot ℝ) ≤ total m t s A B a z := by
    have gain : total n t s A B a z + ((h+d : ℝ) : WithBot ℝ) ≤ total m t s A B a z := by
      unfold total
      rw [e.priced_eq]
      dsimp only
      rw [add_assoc, ← WithBot.coe_add]
      exact add_le_add_right (WithBot.coe_le_coe.mpr uz) _
    rw [show M+d = M-h+(h+d) by ring, WithBot.coe_add]
    exact (add_le_add_left hz ((h+d : ℝ) : WithBot ℝ)).trans gain
  rw [e.priced_eq] at hop
  exact ⟨i,i+1,hop,step i hi ui,step _ hj uj⟩

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
namespace TetrominoDeposition.Sh.Upright.IntegerContacts

variable {b ℓ v ε w h M S P Q T q : ℝ}

/-- Spatial comparison after waiting. Either endpoint may be one step
outside the replacement band. -/
lemma slab_endpoint_cost {i x y U : ℝ} (hx : |x - i| ≤ w + 1)
    (hy : |y - i| ≤ w + 1) (hspatial : |T - U| ≤ |y - x| + h) :
    T ≤ U + (2 * w + 2 + h) := by
  have hxy := abs_sub_le y i x
  rw [abs_sub_comm i x] at hxy
  linarith only [hx, hy, hxy, (abs_le.mp hspatial).2]

/-- Compare a new path of score S with an old optimum M. P and T are
the unaffected prefix and suffix scores. The changed portion earns Q
in time q. At equality in the duration test use the old connection. -/
lemma slab_comparison (hv : 0 ≤ v)
    (herr : ε * ℓ ≤ 0.001 * b * ℓ ∧
      v * (ε * ℓ) + (2 * w + 2 + h) ≤ 0.001 * b * ℓ)
    (hnew : S ≤ P + Q + T)
    (hlong : ε * ℓ ≤ q → ∃ R : ℝ, v * q - ε * ℓ ≤ R ∧ P + R + T ≤ M)
    (hshort : q < ε * ℓ → ∃ U : ℝ, T ≤ U + (2 * w + 2 + h) ∧ P + U ≤ M) :
    S ≤ M + (Q - v * q + 0.001 * b * ℓ) := by
  rcases le_or_gt (ε * ℓ) q with hq | hq
  · obtain ⟨R, hR, hold⟩ := hlong hq
    linarith only [hnew, hR, hold, herr.1]
  · obtain ⟨U, hU, hold⟩ := hshort hq
    linarith only [hnew, hU, hold, herr.2, mul_le_mul_of_nonneg_left hq.le hv]

/-- The single exclusion uses a weak lower cutoff, so the resulting
upper bound is strict for paths with a changed portion. -/
lemma slab_single_exclusion (hcmp : S ≤ M + (Q - v * q + 0.001 * b * ℓ))
    (hexcl : ¬ v * q + 3 * b * ℓ ≤ Q) :
    S < M + 3.001 * b * ℓ := by
  linarith only [hcmp, lt_of_not_ge hexcl]

/-- Required rewards before and after the possible loss from rounding
the marking tolerance up to an integer. -/
lemma slab_thresholds (hcmp : S ≤ M + (Q - v * q + 0.001 * b * ℓ)) :
    (M + 0.999 * b * ℓ ≤ S → v * q + 0.998 * b * ℓ ≤ Q) ∧
    (M + 0.998 * b * ℓ ≤ S → v * q + 0.997 * b * ℓ ≤ Q) := by
  constructor <;> intro hs <;> linarith only [hcmp, hs]

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

open Shells
open Anchor (pre post used)
open BarTest (band connected inside fast)

variable {n m : Counts} {t s u ℓ : Time} {p : History} {i : ℤ} {w v b h ε C : ℝ}

/-- At the beginning and the end of the portion, read both faces of
the corresponding instant. This permits x = y. -/
lemma Portion.inside (P : Portion n m u (u+ℓ) t s i w p) :
    BarTest.inside u ℓ (pre P.x) (post P.y) := by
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
    rw [PathProof.pay_join,PathProof.pay_join,hf',P.fin,show ((P.left.join q).join P.right).start =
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

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

open Shells
open Anchor (pre used)
open BarTest (fast band connected twoFast)

/-- Local information on an old record m, a new record n, and one
deterministic slab. The point connection has a one-site margin for a
possible last jump. Only the two exclusions concern the new field. -/
structure Control (n m : Counts) (u ℓ : Time) (i : ℤ) (w v b h ε C : ℝ) : Prop where
  change : Change n m u (u+ℓ) i w
  velocity : 0 ≤ v
  scale : 0 < b * ℓ
  err : ε * ℓ ≤ 0.001 * b * ℓ ∧
    v * (ε * ℓ) + (2 * w + 2 + h) ≤ 0.001 * b * ℓ
  conn : connected m v u ℓ i (w+1) ε C
  space : ∀ y ∈ Ioc u (u+ℓ), ∀ j ∈ band i (w+1), ∀ k ∈ band i (w+1),
    |continuation m y j - continuation m y k| ≤ |(j : ℝ) - k| + h
  single : ¬ ∃ p, fast n v u ℓ i w (3 * b * ℓ) p
  double : ¬ twoFast n v u ℓ i w (0.995 * b * ℓ)

variable {n m : Counts} {t s u ℓ : Time} {p : History} {i : ℤ} {w v b h ε C : ℝ}
    {A B : Sources}

/-- An upper bound at every starting time and site. -/
lemma Control.upper (H : Control n m u ℓ i w v b h ε C)
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (t : Time) (j : ℤ) : continuation n t j ≤ continuation m t j + 3.001 * b * ℓ := by
  obtain ⟨q,hq,h0,he⟩ := continuation_path hp hs hn t j
  have htail : 0 ≤ continuation n 0 q.finish := by
    obtain ⟨r,hpath,_,hr⟩ := continuation_path hp hs hn 0 q.finish
    rw [← hr, PathProof.word_pay hn.1 (Anchor.span_pre le_rfl) hpath]
    exact le_trans (by positivity) (reward_bounds (ρ := 3/4) (by constructor <;> norm_num) r.word).1
  rcases H.change.bound_or_fast (s := 0) hp hs hn hm bot_le bot_le hq H.velocity H.err H.conn H.space
      (g := 3 * b * ℓ) (by linarith only [H.scale]) with htop | ⟨r,_,hf⟩
  · rw [h0,he] at htop
    linarith only [htop,htail]
  · exact (H.single ⟨r,hf⟩).elim

lemma Control.high (H : Control n m u ℓ i w v b h ε C)
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (hst : s ≤ t) (hsu : s ≤ u) (hq : path n (pre t) (pre s) p)
    (htop : continuation m t p.start + 0.998 * b * ℓ ≤ pay p + continuation n s p.finish) :
    ∃ r, used n r ⊆ used n p ∧ fast n v u ℓ i w (0.995 * b * ℓ) r := by
  refine (H.change.bound_or_fast hp hs hn hm hst hsu hq H.velocity H.err H.conn H.space
    (g := 0.995 * b * ℓ) (by linarith only [H.scale])).resolve_left ?_
  intro he
  linarith only [he,htop,H.scale]

/-- Opposite labels below the slab would force two disjoint fast portions. -/
lemma Control.no_both (H : Control n m u ℓ i w v b h ε C)
    (hp : PathMaxima) (hs : ScoreMaxima) (hc : CutLaw) (hn : good n) (hm : good m)
    (hst : s ≤ t) (hsu : s ≤ u) (hAB : Separated A B) (a : ℤ) :
    ¬ Both n t s A B a (jointBest m t A B a + 0.998 * b * ℓ) := by
  apply no_both_after_slab hp hc hn hst hAB _ _ H.double
  · intro p htop z hz h0 hu
    refine H.high hp hs hn hm hst hsu htop.1 ?_
    rw [h0]
    linarith only [hu,left_le_jointBest m t B a hz]
  · intro p htop z hz h0 hu
    refine H.high hp hs hn hm hst hsu htop.1 ?_
    rw [h0]
    linarith only [hu,right_le_jointBest m t A a hz]

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

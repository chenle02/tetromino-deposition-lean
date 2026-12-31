/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ Mobile, Gain, Typical.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.ShortClock
public import TetrominoDeposition.Sh.UprightContacts.Core.UpperBest
public import TetrominoDeposition.Sh.UprightContacts.Core.Affected
public import TetrominoDeposition.Sh.UprightContacts.LocalTests

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical Shells
open Anchor (pre post)

variable {m n : Counts} {t₀ r s t : Time} {A B : Sources} {k a : ℤ} {M h d C : ℝ}

/-- At this launch the optimal path from k makes no decision, by
noncoincidence. Enter its suffix from k+1, collecting three quarters. -/
lemma continuation_at_launch (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hr : ring n (k+1) r) :
    3/4 + continuation n r k ≤ continuation n r (k+1) := by
  have quiet : ¬ring n k r := by
    have e := ((hn.1 (k+1)).2.2.2.2 r hr).2 k (by omega)
    exact fun h => h.2.ne e.symm
  obtain ⟨p,hp',hk,hval⟩ := continuation_path hp hs hn r k
  have L : IsLayer none (post r) := .inr (.inl rfl)
  have I : post r ∈ Icc (pre r) (pre 0) :=
    ⟨Anchor.pre_le_post r, Prod.Lex.toLex_le_toLex.mpr (.inl (neg_lt_neg hr.1))⟩
  obtain ⟨hl,htail,hfin,hbeg,_⟩ := Anchor.cut_path hp' L I
  have hstay := PathProof.instant_value hn.1 hl
  rw [hbeg,hk,ite_eq_right quiet] at hstay
  have hsplit := PathProof.pay_split hp' (Anchor.on_path hp' L I)
  rw [hval,hstay.2,zero_add] at hsplit
  have hstep : (k,(3/4 : ℝ)) ∈ {w | ∃ q, path n (pre r) (post r) q ∧
      q.start = k+1 ∧ w = (q.finish,pay q)} := by
    change _ ∈ outcomes (Anchor.axis n) none (pre r) (post r) (k+1)
    rw [PathProof.instant hn.1, ite_eq_left hr]
    change |k-(k+1)| ≤ 1 ∧ (3/4 : ℝ) = if k = k+1 then 1 else 3/4
    exact ⟨abs_le.mpr (by omega),ite_eq_right (by omega) |>.symm⟩
  obtain ⟨q,hq,hstart,he⟩ := hstep
  have hqf : q.finish = k := congrArg Prod.fst he.symm
  have hqp : pay q = 3/4 := congrArg Prod.snd he.symm
  have join : q.finish = (p.restrict (post r) (pre 0)).start :=
    hqf.trans (hstay.1.symm.trans hfin)
  have hu := pay_le_continuation hp hs hn (Anchor.glue hq htail join).1
  have hj : (q.join (p.restrict (post r) (pre 0))).start = k+1 := hstart
  rwa [hj, PathProof.pay_join, hqp, ← hsplit] at hu

lemma continuation_mobile (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hr : ∃ r ∈ Ioc t₀ s, ring n (k+1) r) :
    continuation n t₀ k ≤ continuation n s (k+1) := by
  obtain ⟨r,hr,he⟩ := hr
  exact (continuation_mono hp hs hn hr.1.le k).trans
    ((le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3/4)).trans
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

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open Set

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical Shells
open Anchor (pre)
open BarTest (returns)

variable {n m : Counts} {u ℓ s t : Time} {p : History} {i x : ℤ} {w v b h : ℝ}

/-- The prefix ending before the decision at the top of the slab can
be reused verbatim. That decision, if present, belongs to the next piece. -/
lemma Change.prefix_unchanged {e : Time} (chg : Change n m u e i w)
    (hn : regular n) (hm : regular m) (hes : e ≤ s) (hst : s ≤ t)
    (hq : path m (pre t) (pre s) p) : path n (pre t) (pre s) p := by
  refine Anchor.transfer hm hn (Anchor.span_pre hst) hq ?_
  intro r _ hr
  exact Classical.byContradiction fun he =>
    (post_le_pre hr).not_ge ((chg.symm r _ he).1.2.trans hes)

/-- The old path inside (u,u+ℓ], after first cutting at the upper end. -/
abbrev gainPiece (p : History) (u ℓ : Time) : History :=
  (p.restrict (pre (u + ℓ)) (pre 0)).restrict (pre (u + ℓ)) (pre u)

/-- Take the old prefix to i, the fast return in the new field and the
optimal continuation from i below the slab. The endpoint cost only compares
two old free scores at the lower boundary. -/
lemma continuation_gain (hp : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hm : good m) (ch : Change n m u (u + ℓ) i w) (ht : u + ℓ ≤ t)
    (hpath : path m (pre t) (pre 0) p) (hstart : p.start = x)
    (hpay : pay p = continuation m t x) (hsite : p.site (pre (u + ℓ)) = i)
    (hpiece : pay (gainPiece p u ℓ) ≤ (v + b / 10^5) * (ℓ : ℝ))
    (hclose : continuation m u (gainPiece p u ℓ).finish ≤
      continuation m u i + (b / 10^5 * (ℓ : ℝ) + h))
    (hret : returns n u ℓ i w ((v + b) * (ℓ : ℝ))) :
    continuation m t x + (b * (ℓ : ℝ) - 2 * (b / 10^5) * (ℓ : ℝ) - h) ≤
      continuation n t x := by
  have I : pre (u + ℓ) ∈ Icc (pre t) (pre 0) :=
    ⟨(Anchor.span_pre ht).2.2.1, (Anchor.span_pre (show 0 ≤ u + ℓ from bot_le)).2.2.1⟩
  have J : pre u ∈ Icc (pre (u + ℓ)) (pre 0) :=
    ⟨(Anchor.span_pre (show u ≤ u + ℓ from le_self_add)).2.2.1,
      (Anchor.span_pre (show 0 ≤ u from bot_le)).2.2.1⟩
  have L : IsLayer none (pre (u + ℓ)) := .inl rfl
  have K : IsLayer none (pre u) := .inl rfl
  obtain ⟨hl,htail,hfin,hbeg,_⟩ := Anchor.cut_path hpath L I
  obtain ⟨_,hr,hend,_,_⟩ := Anchor.cut_path htail K J
  have prefixPay := pay_add_continuation_le hp hs hn
    (ch.prefix_unchanged hn.1 hm.1 le_rfl ht hl)
  rw [hfin,hsite,hbeg,hstart] at prefixPay
  obtain ⟨q,hq,hqi,hqf,_,hgain⟩ := hret
  have returnPay := pay_add_continuation_le hp hs hn hq
  rw [hqi,hqf,continuation_eq_below hp hs hn hm ch le_rfl i] at returnPay
  have tailPay := pay_le_continuation hp hs hm hr
  change pay ((p.restrict (pre (u + ℓ)) (pre 0)).restrict (pre u) (pre 0)) ≤
    continuation m u ((p.restrict (pre (u + ℓ)) (pre 0)).site (pre u)) at tailPay
  rw [← hend] at tailPay
  unfold gainPiece at hpiece hclose
  rw [← hpay, PathProof.pay_split hpath (Anchor.on_path hpath L I),
    PathProof.pay_split htail (Anchor.on_path htail K J)]
  linarith only [prefixPay,returnPay,tailPay,hpiece,hclose,hgain]

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open Set

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical Shells
open Anchor (pre)
open BarTest (segmentFailure)

variable {m : Counts} {u ℓ s t : Time} {p : History} {i k : ℤ} {v b : ℝ}

/-- Every suffix of the given winner, including a tied winner, is itself
optimal at the site reached before the decision on the cutting clock. -/
lemma continuation_suffix (hp : PathMaxima) (hs : ScoreMaxima) (hm : good m)
    (hst : s ≤ t) (hpath : path m (pre t) (pre 0) p) (hstart : p.start = k)
    (hpay : pay p = continuation m t k) :
    path m (pre s) (pre 0) (p.restrict (pre s) (pre 0)) ∧
    pay (p.restrict (pre s) (pre 0)) = continuation m s (p.site (pre s)) := by
  have I : pre s ∈ Icc (pre t) (pre 0) :=
    ⟨(Anchor.span_pre hst).2.2.1,(Anchor.span_pre (show 0 ≤ s from bot_le)).2.2.1⟩
  have L : IsLayer none (pre s) := .inl rfl
  obtain ⟨hl,hr,hfin,hbeg,_⟩ := Anchor.cut_path hpath L I
  refine ⟨hr,le_antisymm (pay_le_continuation hp hs hm hr) ?_⟩
  have hleft := pay_add_continuation_le hp hs hm hl
  rw [hfin,hbeg,hstart] at hleft
  rw [PathProof.pay_split hpath (Anchor.on_path hpath L I)] at hpay
  linarith only [hleft,hpay]

/-- Both conclusions concern the same actual piece used for the return
comparison. The first ℓ units of its suffix have physical window (u,u+ℓ]. -/
lemma gainPiece_typical (hp : PathMaxima) (hs : ScoreMaxima) (hm : good m)
    (ht : u + ℓ ≤ t) (hpath : path m (pre t) (pre 0) p) (hstart : p.start = k)
    (hpay : pay p = continuation m t k) (hsite : p.site (pre (u + ℓ)) = i)
    (hseg : ¬ segmentFailure m v (u + ℓ) ℓ i (b / 10^5)) :
    pay (gainPiece p u ℓ) ≤ (v + b / 10^5) * (ℓ : ℝ) ∧
      |((gainPiece p u ℓ).finish : ℝ) - i| ≤ b / 10^5 * (ℓ : ℝ) := by
  let q := p.restrict (pre (u + ℓ)) (pre 0)
  obtain ⟨hq,hmax⟩ := continuation_suffix hp hs hm ht hpath hstart hpay
  rw [hsite] at hmax
  have J : pre u ∈ Icc (pre (u + ℓ)) (pre 0) :=
    ⟨(Anchor.span_pre (show u ≤ u + ℓ from le_self_add)).2.2.1,
      (Anchor.span_pre (show 0 ≤ u from bot_le)).2.2.1⟩
  have hend : (gainPiece p u ℓ).finish = q.site (pre u) :=
    (Anchor.cut_path hq (.inl rfl) J).2.2.1
  have hno : ¬ (b / 10^5 * (ℓ : ℝ) < |((gainPiece p u ℓ).finish : ℝ) - i| ∨
      b / 10^5 * (ℓ : ℝ) < |pay (gainPiece p u ℓ) - v * (ℓ : ℝ)|) := by
    intro he
    rw [hend] at he
    apply hseg
    refine ⟨q,hq,hsite,hmax,?_⟩
    dsimp only
    rw [add_tsub_cancel_right]
    exact he
  refine ⟨?_,le_of_not_gt (fun h => hno (.inl h))⟩
  have hu := (abs_le.mp (le_of_not_gt (fun h => hno (.inr h)))).2
  linarith only [hu]

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

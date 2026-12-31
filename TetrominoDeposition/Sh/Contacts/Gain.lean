/-
Le Chen. T:sh-order. Carry the gain from the fast return to the old starting site.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Wait

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Contacts

open Graphical Shells
open Anchor (pre path pay)
open AnchorTest (returns)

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
  rw [← hpay, Anchor.pay_split hpath (Anchor.on_path hpath L I),
    Anchor.pay_split htail (Anchor.on_path htail K J)]
  linarith only [prefixPay,returnPay,tailPay,hpiece,hclose,hgain]

end TetrominoDeposition.Sh.Contacts

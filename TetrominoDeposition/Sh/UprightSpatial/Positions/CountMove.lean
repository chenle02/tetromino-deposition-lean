/-
Le Chen. I8a. Book, Chapter 20. Adapted from SQ1 Q9a, Sh/Spatial/CountMove.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountLocal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Positions

open Upright
open Upright.Spatial (sites count)
open Graphical Shells
open Anchor (pre post)
open BarTest (free band)
open IntegerContacts (Change)

variable {n m : Counts} {t r s u v y ℓ : Time} {w h : ℝ} {i z k : ℤ}
  {p : History} {K : ℕ}

open IntegerContacts (continuation affected pay_add_continuation_le continuation_path)

lemma short_tail (hn : good n) (hsy : s ≤ y) (hy : y ≤ v)
    (hp : path n (pre y) (pre s) p)
    (hd : ¬ chain n s (K+1) p.start (Ioc s v)) :
    |p.finish - p.start| < ((K+1 : ℕ):ℤ) := by
  obtain ⟨⟨_,hr⟩,_⟩ := (PathProof.moves_iff (y := p.finish) (x := p.start)
    (cs := p.word) (r := pay p) hn hsy).mpr ⟨p,hp,rfl,rfl,rfl,rfl⟩
  have h := (Replay.route_short hd (Ioc_subset_Ioc_right hy) hr).2
  omega

/-- A recovery at the same site, or one within the short-tail
distance of the same launch. Include both endpoints of the threshold. -/
lemma move_site (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (ch : Change n m u v z w)
    (dn : t-r ≤ v → ∀ j ∈ band z w, ¬ chain n (t-r) (K+1) j (Ioc (t-r) v))
    (dm : t-r ≤ v → ∀ j ∈ band z w, ¬ chain m (t-r) (K+1) j (Ioc (t-r) v))
    {L : ℝ} (cl : ∀ a j, |continuation m a j - continuation n a j| ≤ L)
    (hi : i ∈ sites n t r h) :
    i ∈ sites m t r (h + 2*L) ∨ ∃ a ∈ band z w, |i-a| < ((K+1:ℕ):ℤ) ∧
      ∃ k ∈ sites m t r (h + 2*L), |k-a| < ((K+1:ℕ):ℤ) := by
  obtain ⟨p,hp',h0,hf,hl⟩ := (sites_iff_piece hn).mp hi
  change continuation n t 0 - h ≤ pay p + continuation n (t-r) i at hl
  have ht := (abs_le.mp (cl t 0)).2
  by_cases H : (affected n m t (t-r) p).Nonempty
  · right
    obtain ⟨a,ha⟩ := (ch.finite hn.1 hm.1 t (t-r) p).isCompact.exists_isGreatest H
    obtain ⟨hy,hj⟩ := ch _ _ ha.1.2.2
    have hsy := (IntegerContacts.post_le_pre ha.1.2.1).le
    have hv := hsy.trans hy.2
    have I : pre a ∈ Icc (pre t) (pre (t-r)) :=
      ⟨ha.1.1,(Anchor.pre_le_post _).trans ha.1.2.1⟩
    obtain ⟨_,hb,hfin,hstart,hend⟩ := Anchor.cut_path hp' (.inl rfl) I
    have hleft := Change.transfer_before hn.1 hm.1 hp' ha
    have hnear := short_tail hn hsy hy.2 hb (dn hv _ hj)
    rw [hend,hf] at hnear
    have hpay := pay_add_continuation_le hp hs hn hb
    rw [hend,hf] at hpay
    rw [PathProof.pay_split hp' (Anchor.on_path hp' (.inl rfl) I)] at hl
    let e := p.site (pre a)
    obtain ⟨q,hq,hq₀,hqpay⟩ := continuation_path hp hs hm a e
    have J : pre (t-r) ∈ Icc (pre a) (pre 0) :=
      ⟨(Anchor.span_pre hsy).2.2.1,(Anchor.span_pre (show 0 ≤ t-r from bot_le)).2.2.1⟩
    obtain ⟨hc,hd,hcend,hcbeg,_⟩ := Anchor.cut_path hq (.inl rfl) J
    have hclose := short_tail hm hsy hy.2 hc (by rw [hcbeg,hq₀]; exact dm hv _ hj)
    rw [hcend,hcbeg,hq₀] at hclose
    refine ⟨e,hj,hnear,q.site (pre (t-r)),?_,hclose⟩
    obtain ⟨hg,hg',_⟩ := Anchor.glue hleft hc (hfin.trans (hcbeg.trans hq₀).symm)
    refine (sites_iff_piece hm).mpr ⟨_,hg,hstart.trans h0,hg'.trans hcend,?_⟩
    rw [PathProof.pay_join]
    rw [PathProof.pay_split hq (Anchor.on_path hq (.inl rfl) J)] at hqpay
    have htail := IntegerContacts.pay_le_continuation hp hs hm hd
    change pay _ + continuation n (t-r) i ≤ continuation n a e at hpay
    change pay _ ≤ continuation m (t-r) (q.site (pre (t-r))) at htail
    change continuation m t 0 - _ ≤ _ + continuation m (t-r) (q.site (pre (t-r)))
    linarith only [hl,hpay,hqpay,htail,ht,(abs_le.mp (cl a e)).1]
  · left
    have hsame := Anchor.transfer hn.1 hm.1 (Anchor.span_pre tsub_le_self) hp'
      fun a h₁ h₂ => Classical.byContradiction fun he => H ⟨a,h₁,h₂,he⟩
    refine (sites_iff_piece hm).mpr ⟨_,hsame,h0,hf,?_⟩
    change continuation m t 0 - _ ≤ _ + continuation m (t-r) i
    linarith only [hl,ht,(abs_le.mp (cl (t-r) i)).1]

end TetrominoDeposition.Sh.UprightSpatial.Positions

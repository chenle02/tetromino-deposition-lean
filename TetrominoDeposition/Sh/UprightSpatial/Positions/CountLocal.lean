/-
Le Chen. I8a. Book, Chapter 20. Adapted from SQ1 Q9a, Sh/Spatial/CountLocal.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountPaths
import Mathlib.Order.Interval.Set.Card
import Mathlib.Data.Int.Interval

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
  {p : History} {L : ℝ}

/-- A forced stay turns the right piece starting just after a launch
into a pre-to-pre path without moving either endpoint. -/
lemma stay_pre (hn : good n) (hp : path n (post y) (pre s) p) :
    ∃ q, path n (pre y) (pre s) q ∧ q.start = p.start ∧ q.finish = p.finish := by
  have hi : (p.start,if ring n p.start y then (1:ℝ) else 0) ∈
      {a | ∃ q, path n (pre y) (post y) q ∧ q.start = p.start ∧ a = (q.finish,pay q)} := by
    change _ ∈ outcomes (Anchor.axis n) none (pre y) (post y) p.start
    rw [PathProof.instant hn.1]
    split <;> simp [exits]
  obtain ⟨q,hq,hs,he⟩ := hi
  have hf : q.finish = p.start := congrArg Prod.fst he.symm
  obtain ⟨hg,hf',_⟩ := Anchor.glue hq hp hf
  exact ⟨_,hg,hs,hf'⟩

/-- A deterministic bound on the radius reached at the observation
from any launch in the enlarged band, on the old field alone. -/
def confinedAt (n : Counts) (s u v : Time) (z i : ℤ) (w L : ℝ) : Prop :=
  ∀ y ∈ Ioc u v, ∀ q, path n (pre y) (pre s) q → q.start ∈ band z (w+1) →
    |(q.finish:ℝ) - i| ≤ L

/-- If an old witness meets the changed box, bound its displacement
from the first affected site in the old record. -/
lemma old_piece (hn : good n) (hm : good m) (ch : Change m n u v z w)
    (hst : s ≤ t) (hp : path n (pre t) (pre s) p)
    (hd : confinedAt n s u v z i w L) :
    path m (pre t) (pre s) p ∨ |(p.finish:ℝ)-i| ≤ L := by
  by_cases h : (IntegerContacts.affected n m t s p).Nonempty
  · right
    obtain ⟨a,ha⟩ := h
    obtain ⟨hy,hj⟩ := ch.symm _ _ ha.2.2
    have hi : pre a ∈ Icc (pre t) (pre s) :=
      ⟨ha.1,(Anchor.pre_le_post a).trans ha.2.1⟩
    obtain ⟨_,he,_,_,hf⟩ := Anchor.cut_path hp (Anchor.span_instant a).1 hi
    have hb : |(p.site (pre a) : ℝ)-z| ≤ w+1 := le_trans hj (by linarith)
    have ht := hd _ hy _ he hb
    rwa [hf] at ht
  · exact .inl (Anchor.transfer hn.1 hm.1 (Anchor.span_pre hst) hp fun a h₁ h₂ =>
      Classical.byContradiction fun he => h ⟨a,h₁,h₂,he⟩)

/-- For a new witness use its last affected launch. The right piece
is already a path on the old record, including when the launch jumps. -/
lemma new_piece (hn : good n) (hm : good m) (ch : Change m n u v z w)
    (hst : s ≤ t) (hp : path m (pre t) (pre s) p)
    (hd : confinedAt n s u v z i w L) :
    path n (pre t) (pre s) p ∨ |(p.finish:ℝ)-i| ≤ L := by
  rcases ch.portion hm.1 hn.1 hst hp with he|hP
  · exact .inl he
  right
  obtain ⟨P⟩ := hP
  have hb : |(P.right.start:ℝ)-z| ≤ w+1 := by rw [← P.last]; exact P.close
  obtain ⟨q,hq,hs,hf⟩ := stay_pre hn P.rpath
  have ht := hd _ ⟨P.du,P.xy.trans P.dv⟩ _ hq (by rw [hs]; exact hb)
  rwa [hf,P.fin] at ht

open IntegerContacts (continuation pay_add_continuation_le continuation_eq_below)

/-- A gain forces every new winner to visit the neighbourhood.
A bounded gain preserves all old witnesses outside the neighbourhood. -/
lemma compare_counts (hp : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hm : good m) (ch : Change m n u v z w) (hsu : t-r ≤ u)
    (hd : confinedAt n (t-r) u v z i w L)
    (hg : free n t 0 < free m t 0) {a : ℝ} (hu : free m t 0 ≤ free n t 0 + (a-h))
    (hx : k ∈ sites m t r 0) :
    |(k:ℝ)-i| ≤ L ∧ count n t r h ≤ count m t r a + (2*⌈L⌉₊ + 1) := by
  have he : ∀ j, free m (t-r) j = free n (t-r) j :=
    continuation_eq_below hp hs hm hn ch hsu
  constructor
  · obtain ⟨p,hp',h0,hf,hq⟩ := (sites_iff_piece hm).mp hx
    rw [sub_zero,he] at hq
    rcases new_piece hn hm ch tsub_le_self hp' hd with hold|hclose
    · have hb := pay_add_continuation_le hp hs hn hold
      rw [h0,hf] at hb
      exact (hg.not_ge (hq.trans hb)).elim
    · rwa [hf] at hclose
  · let K := ⌈L⌉₊
    have hsub : sites n t r h ⊆ sites m t r a ∪ Icc (i-K) (i+K) := by
      intro j hj
      obtain ⟨p,hp',h0,hf,hq⟩ := (sites_iff_piece hn).mp hj
      rcases old_piece hn hm ch tsub_le_self hp' hd with hnew|hclose
      · left
        refine (sites_iff_piece hm).mpr ⟨p,hnew,h0,hf,?_⟩
        rw [he]
        linarith only [hu,hq]
      · right
        rw [hf] at hclose
        have hi : |j-i| ≤ (K:ℤ) := by exact_mod_cast hclose.trans (Nat.le_ceil L)
        rw [mem_Icc]
        obtain ⟨_,_⟩ := abs_le.mp hi
        omega
    refine (ncard_le_ncard hsub ((sites_finite hp hm t r a).union (finite_Icc _ _))).trans ?_
    apply (ncard_union_le _ _).trans
    rw [Set.ncard_Icc,Int.card_Icc]
    unfold count K
    omega

end TetrominoDeposition.Sh.UprightSpatial.Positions

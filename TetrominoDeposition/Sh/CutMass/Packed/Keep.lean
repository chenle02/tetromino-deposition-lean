/- Le Chen. A4. Replaying a trajectory preserves every original
decision post. Count posts rather than comparing numerical launch keys
across fields. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Outer
public import TetrominoDeposition.Sh.Anchor.Keys
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Shells.CuttingPlanarity (cutting pre_lt_post)

variable {n m : Counts} {a b c l u : Layer} {p q : History}

/-- Same spatial trace at both faces of all times. -/
def Trace (a b : Layer) (p q : History) : Prop :=
  ∀ c, IsLayer none c → c ∈ Icc a b → q.site c = p.site c

private lemma post_card (n : Counts) (hp : path n a b p) :
    (p.steps.map Decision.post).toFinset.card = p.steps.length := by
  have h : (p.steps.map Decision.post).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact hp.1.2.2.2.1.imp fun h => ne_of_lt h
  rw [List.toFinset_card_of_nodup h,List.length_map]

lemma pay_mono (hn : regular n) (hm : regular m) (keep : ∀ i t, ring n i t → ring m i t)
    (hs : Span a b) (hp : path n a b p) (hq : path m a b q) (he : Trace a b p q) :
    pay p ≤ pay q := by
  have sub : (p.steps.map Decision.post).toFinset ⊆ (q.steps.map Decision.post).toFinset := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨t,ht,ht',hr,hx,_⟩ := step_info hn hs hp hd
    have he' := he (pre t) (span_instant t).1 ⟨ht,(pre_le_post t).trans ht'⟩
    have hr' : ring m (q.site (pre t)) t := he'.symm ▸ keep _ _ hr
    obtain ⟨e,he,heq,_⟩ := hq.1.2.2.2.2.2 (pre t) (post t) (some (q.site (pre t),true))
      (hq.2.1.trans_le ht) (ht'.trans_eq hq.2.2.symm)
      ((required hm (post_zero t)).mpr ⟨t,hr',rfl,rfl,rfl⟩)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,heq.trans hx.symm⟩)
  have h := Finset.card_le_card sub
  rw [post_card n hp,post_card m hq] at h
  exact Nat.cast_le.mpr h

lemma pay_piece (hn : regular n) (hm : regular m) (keep : ∀ i t, ring n i t → ring m i t)
    (hs : Span a b) (hp : path n a b p) (hq : path m a b q) (he : Trace a b p q)
    (hl : IsLayer none l) (hu : IsLayer none u) (ha : a ≤ l) (hlu : l ≤ u) (hb : u ≤ b) :
    pay (p.restrict l u) ≤ pay (q.restrict l u) := by
  have h₁ := (cutting (axis n)).1 _ none hp.1 _ _ hl hu
    ⟨hp.2.1.trans_le ha,hlu,hb.trans_eq hp.2.2.symm⟩
  have h₂ := (cutting (axis m)).1 _ none hq.1 _ _ hl hu
    ⟨hq.2.1.trans_le ha,hlu,hb.trans_eq hq.2.2.symm⟩
  refine pay_mono hn hm keep ⟨hl,hu,hlu,hb.trans hs.2.2.2⟩ h₁.1 h₂.1 ?_
  intro c hc hw
  rw [h₁.2 c hw,h₂.2 c hw,he c hc ⟨ha.trans hw.1,hw.2.trans hb⟩]

lemma middle_increase (hn : regular n) (hm : regular m) (keep : ∀ i t, ring n i t → ring m i t)
    (hs : Span a b) (hp : path n a b p) (hq : path m a b q) (he : Trace a b p q)
    (hl : IsLayer none l) (hu : IsLayer none u) (ha : a ≤ l) (hlu : l ≤ u) (hb : u ≤ b) :
    pay (q.restrict l u) - pay (p.restrict l u) ≤ pay q - pay p := by
  have h {a b : Layer} := pay_piece (l := a) (u := b) hn hm keep hs hp hq he
  linarith only [h hs.1 hl le_rfl ha (hlu.trans hb),h hu hs.2.1 (ha.trans hlu) hb le_rfl,
    Site.split_three hp hl hu ha hlu hb,Site.split_three hq hl hu ha hlu hb]

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

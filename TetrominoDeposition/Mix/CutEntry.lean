/-
Le Chen. Proof of D9 of plan (c), first piece: the first and the last layer at which a path is
in the cylinder or one site further out, and the parts of the path before and after them,
which are paths of the new field.
-/
module

public import TetrominoDeposition.Exchange.OptionsEnter
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix

open Cell (AxisZ)
open Exchange
open Shells
open Shells.Count.Exc
open Shells.Interior (certTimes certTimes_finite cert_after_le_before)
open Shells.Diameter (splice_before_lt_after)
open Shells.Transfers (decision_bounds)

variable {X Y : AxisZ} {lo hi : ℝ} {F G : Set ℤ} {p : History}

/-- The path p is in G at the layer c, in the closed time interval. -/
def InAt (lo hi : ℝ) (G : Set ℤ) (p : History) (c : Layer) : Prop :=
  IsLayer none c ∧ before lo ≤ c ∧ c ≤ after hi ∧ p.site c ∈ G

/-- The first layer in G. -/
lemma first_layer (hy : Cutting Y) (hp : p.Valid Y none) (h1 : p.first ≤ before lo)
    (h2 : after hi ≤ p.last) (h : ∃ c, InAt lo hi G p c) :
    ∃ a, InAt lo hi G p a ∧ ∀ c, InAt lo hi G p c → a ≤ c := by
  obtain ⟨c₀,hc₀⟩ := h
  by_cases h0 : p.site (before lo) ∈ G
  · exact ⟨before lo,⟨.inl rfl,le_rfl,hc₀.2.1.trans hc₀.2.2.1,h0⟩,fun c hc => hc.2.1⟩
  let A := {t ∈ certTimes p | t ∈ Icc lo hi ∧ p.site (after t) ∈ G}
  have key : ∀ c, InAt lo hi G p c → ∃ s ∈ A, after s ≤ c := by
    rintro c ⟨hc,hl,hr,hs⟩
    obtain ⟨s,q1,q2,q3,q4⟩ := (visits hy hp (.inl rfl) hc ⟨h1,hl,hr.trans h2⟩
      (fun e => h0 (e ▸ hs))).2
    exact ⟨s,⟨q1,⟨Interior.time_mono q2,Interior.time_mono (q3.trans hr)⟩,q4 ▸ hs⟩,q3⟩
  obtain ⟨s₀,hs₀,-⟩ := key c₀ hc₀
  obtain ⟨t,ht⟩ := lower ((certTimes_finite p).subset (show A ⊆ _ from fun _ k => k.1)) ⟨s₀,hs₀⟩
  refine ⟨after t,⟨.inr (.inl rfl),(Selected.before_mono ht.1.2.1.1).trans
    (splice_before_lt_after t).le,Selected.after_mono ht.1.2.1.2,ht.1.2.2⟩,fun c hc => ?_⟩
  obtain ⟨s,hs,hsc⟩ := key c hc
  exact (Selected.after_mono (ht.2 hs)).trans hsc

/-- The last layer in G. If it is not the end of the interval, the path leaves G there. -/
lemma last_layer (hy : Cutting Y) (hp : p.Valid Y none) (h1 : p.first ≤ before lo)
    (h2 : after hi ≤ p.last) (h : ∃ c, InAt lo hi G p c) :
    ∃ a, InAt lo hi G p a ∧ (∀ c, InAt lo hi G p c → c ≤ a) ∧
      (a = after hi ∨ ∃ t, a = before t ∧ p.site (after t) ∉ G) := by
  obtain ⟨c₀,hc₀⟩ := h
  by_cases h0 : p.site (after hi) ∈ G
  · exact ⟨after hi,⟨.inr (.inl rfl),hc₀.2.1.trans hc₀.2.2.1,le_rfl,h0⟩,
      fun c hc => hc.2.2.1,.inl rfl⟩
  let A := {t ∈ certTimes p | t ∈ Icc lo hi ∧ p.site (before t) ∈ G}
  have key : ∀ c, InAt lo hi G p c → ∃ s ∈ A, c ≤ before s := by
    rintro c ⟨hc,hl,hr,hs⟩
    obtain ⟨s,q1,q2,q3,q4⟩ := (visits hy hp hc (.inr (.inl rfl)) ⟨h1.trans hl,hr,h2⟩
      (fun e => h0 (e ▸ hs))).1
    exact ⟨s,⟨q1,⟨Interior.time_mono (hl.trans q2),Interior.time_mono q3⟩,q4 ▸ hs⟩,q2⟩
  obtain ⟨s₀,hs₀,-⟩ := key c₀ hc₀
  obtain ⟨t,ht⟩ := upper ((certTimes_finite p).subset (show A ⊆ _ from fun _ k => k.1)) ⟨s₀,hs₀⟩
  have hmax : ∀ c, InAt lo hi G p c → c ≤ before t := fun c hc => by
    obtain ⟨s,hs,hsc⟩ := key c hc
    exact hsc.trans (Selected.before_mono (ht.2 hs))
  refine ⟨before t,⟨.inl rfl,Selected.before_mono ht.1.2.1.1,
    (splice_before_lt_after t).le.trans (Selected.after_mono ht.1.2.1.2),ht.1.2.2⟩,hmax,
    .inr ⟨t,rfl,fun k => ?_⟩⟩
  exact absurd (hmax _ ⟨.inr (.inl rfl),(Selected.before_mono ht.1.2.1.1).trans
    (splice_before_lt_after t).le,Selected.after_mono ht.1.2.1.2,k⟩)
    (not_le.mpr (splice_before_lt_after t))

/-- The part up to the first layer in G is a path of X. -/
lemma entry_before (hy : Cutting Y) (h : AgreeOff lo hi F X Y) (hFG : F ⊆ G) (hp : p.Valid Y none)
    (h1 : p.first ≤ before lo) (h2 : after hi ≤ p.last) {a : Layer} (ha : InAt lo hi G p a)
    (hm : ∀ c, InAt lo hi G p c → a ≤ c) :
    (p.restrict p.first a).Across X none p.first a := by
  refine keep_piece hy h hp hp.1 ha.1 ⟨le_rfl,h1.trans ha.2.1,ha.2.2.1.trans h2⟩ ?_
  intro t ht _ hr k
  exact absurd (hm _ ⟨.inl rfl,Selected.before_mono ht.1,(splice_before_lt_after t).le.trans
    (Selected.after_mono ht.2),hFG k⟩) (not_le.mpr ((splice_before_lt_after t).trans_le hr))

/-- The part from the last layer in G is a path of X, if G contains every site next to F. -/
lemma entry_after (hy : Cutting Y) (h : AgreeOff lo hi F X Y)
    (hFG : ∀ i ∈ F, ∀ k : ℤ, |(k:ℝ)-i| ≤ 1 → k ∈ G) (hp : p.Valid Y none)
    (h1 : p.first ≤ before lo) (h2 : after hi ≤ p.last) {a : Layer} (ha : InAt lo hi G p a)
    (hm : ∀ c, InAt lo hi G p c → c ≤ a)
    (he : a = after hi ∨ ∃ t, a = before t ∧ p.site (after t) ∉ G) :
    (p.restrict a p.last).Across X none a p.last := by
  refine keep_piece hy h hp ha.1 hp.2.1 ⟨h1.trans ha.2.1,ha.2.2.1.trans h2,le_rfl⟩ ?_
  intro t ht hl hr k
  have hb : before t ≤ a := hm _ ⟨.inl rfl,Selected.before_mono ht.1,
    (splice_before_lt_after t).le.trans (Selected.after_mono ht.2),hFG _ k _ (by simp)⟩
  have hab : a = before t := le_antisymm hl hb
  rcases he with e | ⟨s,e,hs⟩
  · exact absurd (hab.symm.trans e ▸ (splice_before_lt_after t).trans_le
      (Selected.after_mono ht.2)) (lt_irrefl _)
  · have hst : s = t := by
      have := congrArg time (e.symm.trans hab)
      exact this
    subst hst
    exact hs (hFG _ k _ (step hy hp (h1.trans (Selected.before_mono ht.1)) hr))

/-- A path that is never in F is a path of X. -/
lemma never_in (h : AgreeOff lo hi F X Y) (hFG : F ⊆ G) (hp : p.Valid Y none)
    (hn : ∀ c, ¬ InAt lo hi G p c) : p.Valid X none := by
  refine (Diameter.splice_persist (Y := X) ⟨hp,rfl,rfl⟩ ?_).1
  intro t _ _ e
  exact (h t _ fun q => hn (before t) ⟨.inl rfl,Selected.before_mono q.1.1,
    (splice_before_lt_after t).le.trans (Selected.after_mono q.1.2),hFG q.2⟩).symm

end TetrominoDeposition.Mix

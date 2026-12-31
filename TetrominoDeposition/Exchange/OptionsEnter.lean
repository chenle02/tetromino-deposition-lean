/-
Le Chen. A path of the new system is a path of the old one up to its first arrival in the
changed box, and again just after its last departure from it. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ExcDecompose
public import TetrominoDeposition.Shells.Count.ExcChange
public import TetrominoDeposition.Shells.Interior.LocalWide

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ Tag)
open Shells
open Shells.Count.Exc
open Shells.Interior (certTimes certTimes_finite cert_after_le_before)
open Shells.Diameter (splice_before_lt_after splice_persist)
open Shells.Transfers (decision_bounds)

/-- The two systems have the same launches off the closed box. -/
def AgreeOff (lo hi : ℝ) (F : Set ℤ) (X Y : AxisZ) : Prop :=
  ∀ t (z : Tag), ¬ (t ∈ Icc lo hi ∧ z.1 ∈ F) → (Launch X t z ↔ Launch Y t z)

lemma AgreeOff.symm {lo hi : ℝ} {F : Set ℤ} {X Y : AxisZ} (h : AgreeOff lo hi F X Y) :
    AgreeOff lo hi F Y X := fun t z k => (h t z k).symm

variable {X Y : AxisZ} {lo hi : ℝ} {F : Set ℤ} {p : History} {a c : Layer}

/-- A piece that never waits for a changed launch is a path of the other system. -/
lemma keep_piece (hy : Cutting Y) (h : AgreeOff lo hi F X Y) (hp : p.Valid Y none)
    (ha : IsLayer none a) (hc : IsLayer none c) (hw : p.Within a c)
    (hs : ∀ t ∈ Icc lo hi, a ≤ before t → after t ≤ c → p.site (before t) ∉ F) :
    (p.restrict a c).Across X none a c := by
  obtain ⟨hq,hq'⟩ := hy.1 p none hp a c ha hc hw
  refine splice_persist (Y := X) hq ?_
  intro t hl hr e
  rw [hq' _ ⟨hl,(splice_before_lt_after t).le.trans hr⟩]
  exact (h t _ fun k => hs t k.1 hl hr k.2).symm

/-- First arrival. -/
lemma first_in (hy : Cutting Y) (h : AgreeOff lo hi F X Y) (hp : p.Valid Y none)
    (h1 : p.first ≤ before lo) (h2 : after hi ≤ p.last) (hab : lo ≤ hi) :
    (∀ t ∈ Icc lo hi, p.site (before t) ∉ F) ∨
    ∃ a, IsLayer none a ∧ before lo ≤ a ∧ a ≤ after hi ∧ p.site a ∈ F ∧
      (p.restrict p.first a).Across X none p.first a := by
  have hlh : before lo ≤ before hi := Selected.before_mono hab
  have h3 : before hi ≤ after hi := (splice_before_lt_after hi).le
  by_cases h0 : p.site (before lo) ∈ F
  · refine .inr ⟨before lo,.inl rfl,le_rfl,hlh.trans h3,h0,?_⟩
    refine keep_piece hy h hp hp.1 (.inl rfl) ⟨le_rfl,h1,(hlh.trans h3).trans h2⟩ ?_
    intro t ht _ hr
    exact absurd ht.1 (not_le.mpr (cert_after_le_before.mp hr))
  let A := {t ∈ certTimes p | t ∈ Icc lo hi ∧ p.site (after t) ∈ F}
  -- a site of F before time t was reached at an earlier decision
  have key : ∀ t ∈ Icc lo hi, p.site (before t) ∈ F → ∃ s ∈ A, s < t := by
    intro t ht hs
    have hb : before lo ≤ before t := Selected.before_mono ht.1
    have hb' : before t ≤ p.last := ((Selected.before_mono ht.2).trans h3).trans h2
    obtain ⟨s,q1,q2,q3,q4⟩ := (visits hy hp (.inl rfl) (.inl rfl) ⟨h1,hb,hb'⟩
      (fun e => h0 (e ▸ hs))).2
    have hst := cert_after_le_before.mp q3
    have hls : lo ≤ s := Interior.time_mono q2
    exact ⟨s,⟨q1,⟨hls,hst.le.trans ht.2⟩,q4 ▸ hs⟩,hst⟩
  by_cases he : A.Nonempty
  · obtain ⟨t,ht⟩ := lower ((certTimes_finite p).subset (show A ⊆ _ from fun _ k => k.1)) he
    obtain ⟨b1,b2⟩ := decision_bounds hp ht.1.1
    have hb : before lo ≤ after t :=
      (Selected.before_mono ht.1.2.1.1).trans (splice_before_lt_after t).le
    refine .inr ⟨after t,.inr (.inl rfl),hb,Selected.after_mono ht.1.2.1.2,ht.1.2.2,?_⟩
    refine keep_piece hy h hp hp.1 (.inr (.inl rfl)) ⟨le_rfl,h1.trans hb,b2⟩ ?_
    intro s hs _ hr k
    obtain ⟨u,hu,hus⟩ := key s hs k
    have hst : s ≤ t := Interior.time_mono hr
    exact absurd (ht.2 hu) (not_le.mpr (hus.trans_le hst))
  · exact .inl fun t ht k => he ((key t ht k).imp fun _ q => q.1)

/-- Last departure. The cut is just after it, so the site may be next to F. -/
lemma last_out (hy : Cutting Y) (h : AgreeOff lo hi F X Y) (hp : p.Valid Y none)
    (h1 : p.first ≤ before lo) (h2 : after hi ≤ p.last)
    (ha : IsLayer none a) (hla : before lo ≤ a) (hah : a ≤ after hi) (haF : p.site a ∈ F) :
    ∃ c, IsLayer none c ∧ a ≤ c ∧ c ≤ after hi ∧
      (∃ i ∈ F, |(p.site c:ℝ)-i| ≤ 1) ∧
      (p.restrict c p.last).Across X none c p.last := by
  by_cases h0 : p.site (after hi) ∈ F
  · refine ⟨after hi,.inr (.inl rfl),hah,le_rfl,⟨_,h0,by simp⟩,?_⟩
    refine keep_piece hy h hp (.inr (.inl rfl)) hp.2.1 ⟨h1.trans (hla.trans hah),h2,le_rfl⟩ ?_
    intro t ht hl _
    exact absurd ht.2 (not_le.mpr (cert_after_le_before.mp hl))
  let A := {t ∈ certTimes p | t ∈ Icc lo hi ∧ p.site (before t) ∈ F}
  -- a layer in F is followed by a decision which starts in F
  have key : ∀ d, IsLayer none d → before lo ≤ d → d ≤ after hi → p.site d ∈ F →
      ∃ s ∈ A, d ≤ before s := by
    intro d hd hl hr hs
    obtain ⟨s,q1,q2,q3,q4⟩ := (visits hy hp hd (.inr (.inl rfl)) ⟨h1.trans hl,hr,h2⟩
      (fun e => h0 (e ▸ hs))).1
    exact ⟨s,⟨q1,⟨Interior.time_mono (hl.trans q2),Interior.time_mono q3⟩,q4 ▸ hs⟩,q2⟩
  obtain ⟨u,hu,hau⟩ := key a ha hla hah haF
  obtain ⟨t,ht⟩ := upper ((certTimes_finite p).subset (show A ⊆ _ from fun _ k => k.1)) ⟨u,hu⟩
  obtain ⟨b1,b2⟩ := decision_bounds hp ht.1.1
  have hat : a ≤ after t :=
    hau.trans ((Selected.before_mono (ht.2 hu)).trans (splice_before_lt_after t).le)
  refine ⟨after t,.inr (.inl rfl),hat,Selected.after_mono ht.1.2.1.2,
    ⟨_,ht.1.2.2,step hy hp b1 b2⟩,?_⟩
  refine keep_piece hy h hp (.inr (.inl rfl)) hp.2.1 ⟨h1.trans (hla.trans hat),b2,le_rfl⟩ ?_
  intro s hs hl _ k
  obtain ⟨u',hu',hsu⟩ := key (before s) (.inl rfl) (Selected.before_mono hs.1)
    ((Selected.before_mono hs.2).trans (splice_before_lt_after hi).le) k
  exact absurd ((Interior.time_mono hsu).trans (ht.2 hu'))
    (not_le.mpr (cert_after_le_before.mp hl))

/-- A path of Y is a path of X, or it has a middle piece between two cuts in the
box, and the two outer pieces are paths of X. -/
theorem enter (hy : Cutting Y) (h : AgreeOff lo hi F X Y) (hp : p.Valid Y none)
    (h1 : p.first ≤ before lo) (h2 : after hi ≤ p.last) (hab : lo ≤ hi) :
    p.Valid X none ∨ ∃ a c, IsLayer none a ∧ IsLayer none c ∧ p.Within a c ∧
      before lo ≤ a ∧ c ≤ after hi ∧ p.site a ∈ F ∧ (∃ i ∈ F, |(p.site c:ℝ)-i| ≤ 1) ∧
      (p.restrict p.first a).Across X none p.first a ∧
      (p.restrict c p.last).Across X none c p.last := by
  rcases first_in hy h hp h1 h2 hab with k | ⟨a,ha,hl,hr,hs,hq⟩
  · refine .inl (splice_persist (Y := X) ⟨hp,rfl,rfl⟩ ?_).1
    exact fun t _ _ e => (h t _ fun q => k t q.1 q.2).symm
  · obtain ⟨c,hc,hac,hch,hi',hq'⟩ := last_out hy h hp h1 h2 ha hl hr hs
    exact .inr ⟨a,c,ha,hc,⟨h1.trans hl,hac,hch.trans h2⟩,hl,hch,hs,hi',hq,hq'⟩

end TetrominoDeposition.Exchange

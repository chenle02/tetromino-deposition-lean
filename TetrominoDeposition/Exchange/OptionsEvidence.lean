/-
Le Chen. The two witness paths with new connections across the box are the evidence used
by the count of meetings. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsReplace
public import TetrominoDeposition.Shells.Count.Witness
public import TetrominoDeposition.Shells.Count.Setup

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ Tag)
open Shells
open Shells.Count

variable {Y : AxisZ}

/-- A path does not move at a time without launches. -/
lemma quiet_site (hy : Cutting Y) {p : History} (hp : p.Valid Y none) {t : ℝ}
    (hq : ∀ w, ¬ Launch Y t w) (h1 : p.first ≤ before t) (h2 : after t ≤ p.last) :
    p.site (before t) = p.site (after t) := by
  by_contra hne
  obtain ⟨s,⟨d,hd,rfl⟩,q1,q2,-⟩ := (Exc.visits hy hp (.inl rfl) (.inr (.inl rfl))
    ⟨h1,(Diameter.splice_before_lt_after t).le,h2⟩ hne).1
  obtain ⟨_,_,a,_,hr⟩ := hp.2.2.2.2.1 d hd
  obtain ⟨s,e,hl,_,he,_⟩ := Diameter.splice_required.mp hr
  have hs : time d.post = s := by rw [he]; rfl
  have ht : s = t := le_antisymm (hs ▸ Interior.time_mono q2) (hs ▸ Interior.time_mono q1)
  exact hq _ (ht ▸ hl)

/-- For one class: the outer pieces, the new connection and the bounds they satisfy. -/
structure Bridge (v N r B W C : ℝ) (z : Centre) (Y : AxisZ) (b : Rewards) (j : Bool)
    (L M R : History) (i k : ℤ) : Prop where
  left : L.Across Y none (before 0) (entrance r z) ∧ L.finish = i
  mid : M.Across Y none (entrance r z) (exitLayer r z) ∧ M.start = i ∧ M.finish = k
  right : R.Across Y none (exitLayer r z) (after N) ∧ R.start = k
  score : ∃ s t m : ℝ, (b j).1 L.start = ↑s ∧ (b j).2 R.finish = ↑t ∧
    Maximum (whole N Y) (price b j) ↑m ∧
    m - (s + t + (L.centered v + M.centered v + R.centered v) + v*N) ≤ C*B
  low : ∀ c, L.On none c → time c ∈ Icc (z.1-8*r) (z.1+8*r) → L.site c ∈ siteWindow z.2 (C*W)
  near : M.Confined none (siteWindow z.2 (C*W))
  high : ∀ c, R.On none c → time c ∈ Icc (z.1-8*r) (z.1+8*r) → R.site c ∈ siteWindow z.2 (C*W)
  gain : ∀ q, Endpoints Y none (entrance r z) (exitLayer r z) i k q → q.centered v ≤ C*B
  links : ∀ c, IsLayer none c → ∀ x, InBox r W z (time c) x →
    Link v B W C z.2 Y (entrance r z) c i x ∧ Link v B W C z.2 Y c (exitLayer r z) x k

variable {v N r B W C : ℝ} {z : Centre} {b : Rewards} {L M R : Bool → History} {i k : Bool → ℤ}

theorem evidence_of (hy : Cutting Y) (hr : Room N r z)
    (hquiet : ∀ w, ¬ Launch Y (z.1-2*r) w)
    (h : ∀ j, Bridge v N r B W C z Y b j (L j) (M j) (R j) (i j) (k j))
    (hd : ∀ c, IsLayer none c → before 0 ≤ c → c ≤ entrance r z →
      (L false).site c ≠ (L true).site c) :
    Evidence v N r B W C z Y b := by
  have rl (j) : Ride v Y (before 0) (entrance r z) (L j).start (i j) ((L j).centered v) (L j) :=
    ⟨(h j).left.1,rfl,(h j).left.2,le_rfl⟩
  have rm (j) : Ride v Y (entrance r z) (exitLayer r z) (i j) (k j) ((M j).centered v) (M j) :=
    ⟨(h j).mid.1,(h j).mid.2.1,(h j).mid.2.2,le_rfl⟩
  have rr (j) : Ride v Y (exitLayer r z) (after N) (k j) (R j).finish ((R j).centered v) (R j) :=
    ⟨(h j).right.1,(h j).right.2,rfl,le_rfl⟩
  have h1 (j) := (rl j).join (rm j) hy
  have h2 (j) := (h1 j).join (rr j) hy
  have hle : entrance r z ≤ exitLayer r z :=
    (rm false).path.2.1 ▸ (rm false).path.2.2 ▸ (rm false).path.1.2.2.1
  have h0 : before 0 ≤ entrance r z :=
    (rl false).path.2.1 ▸ (rl false).path.2.2 ▸ (rl false).path.1.2.2.1
  have hN : exitLayer r z ≤ after N :=
    (rr false).path.2.1 ▸ (rr false).path.2.2 ▸ (rr false).path.1.2.2.1
  let p (j) := ((L j).join (M j)).join (R j)
  have hw (j) : whole N Y (p j) := (h2 j).path
  have sl (j c) (hc : c ∈ Icc (before 0) (entrance r z)) : (p j).site c = (L j).site c :=
    (((h1 j).sites (rr j) hy).1 c ⟨hc.1,hc.2.trans hle⟩).trans (((rl j).sites (rm j) hy).1 c hc)
  have sm (j c) (hc : c ∈ Icc (entrance r z) (exitLayer r z)) : (p j).site c = (M j).site c :=
    (((h1 j).sites (rr j) hy).1 c ⟨h0.trans hc.1,hc.2⟩).trans (((rl j).sites (rm j) hy).2 c hc)
  have sr (j c) (hc : c ∈ Icc (exitLayer r z) (after N)) : (p j).site c = (R j).site c :=
    ((h1 j).sites (rr j) hy).2 c hc
  have ea (j) : (p j).site (entrance r z) = i j := by
    rw [sl j _ ⟨h0,le_rfl⟩,← (h j).left.2,History.finish,(rl j).path.2.2]
  have eb (j) : (p j).site (exitLayer r z) = k j := by
    rw [sm j _ ⟨hle,le_rfl⟩,← (h j).mid.2.2,History.finish,(rm j).path.2.2]
  refine ⟨p,?_,fun j => ⟨?_,?_,?_,?_⟩⟩
  · -- the prefixes stay apart
    intro c hc hm
    obtain ⟨m1,m2,m3⟩ := hm
    have hc0 : before 0 ≤ c := (hw false).2.1 ▸ m1.2.1
    by_cases hx : c ≤ entrance r z
    · rw [sl false c ⟨hc0,hx⟩,sl true c ⟨hc0,hx⟩] at m3
      exact hd c m1.1 hc0 hx m3
    · have hca : c = after (z.1-2*r) := by
        rcases m1.1 with e | e | e
        · exact absurd (e ▸ Selected.before_mono hc) hx
        · have ht : time c = z.1-2*r := le_antisymm hc (Interior.time_mono (not_le.mp hx).le)
          rw [← ht]; exact e
        · exact absurd rfl e.1
      have q (j) : (p j).site c = (L j).site (entrance r z) := by
        rw [hca,← sl j _ ⟨h0,le_rfl⟩]
        refine (quiet_site hy (hw j).1 hquiet ((hw j).2.1.trans_le h0) ?_).symm
        rw [(hw j).2.2]
        exact (Selected.after_mono (by linarith [hr.pos] : z.1-2*r ≤ z.1+2*r)).trans hN
      rw [q,q] at m3
      exact hd _ (.inl rfl) h0 le_rfl m3
  · obtain ⟨s,t,m,hs,ht,hm,hl⟩ := (h j).score
    exact charge_lower hm hs ht (h2 j) hl
  · intro c hc ht
    have hc0 : before 0 ≤ c := (hw j).2.1 ▸ hc.2.1
    have hcN : c ≤ after N := (hw j).2.2 ▸ hc.2.2
    rcases le_total c (entrance r z) with hx | hx
    · rw [sl j c ⟨hc0,hx⟩]
      exact (h j).low c ⟨hc.1,(rl j).path.2.1.trans_le hc0,hx.trans_eq (rl j).path.2.2.symm⟩ ht
    rcases le_total c (exitLayer r z) with hx' | hx'
    · rw [sm j c ⟨hx,hx'⟩]
      exact (h j).near c ⟨hc.1,(rm j).path.2.1.trans_le hx,hx'.trans_eq (rm j).path.2.2.symm⟩
    · rw [sr j c ⟨hx',hcN⟩]
      exact (h j).high c ⟨hc.1,(rr j).path.2.1.trans_le hx',hcN.trans_eq (rr j).path.2.2.symm⟩ ht
  · obtain ⟨q1,q2,q3⟩ := Diameter.splice_restrict hy (hw j).1 (.inl rfl) (.inr (.inl rfl))
      (hr.inside (hw j))
    exact (h j).gain _ ⟨q1,q2.trans (ea j),q3.trans (eb j)⟩
  · intro c hc x hx
    have hh := (h j).links c hc x hx
    exact ⟨(ea j).symm ▸ hh.1,(eb j).symm ▸ hh.2⟩

end TetrominoDeposition.Exchange

/-
Le Chen. Stay inside up to the first exit and after the last return. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ExcChange

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (splice_restrict splice_start splice_before_lt_after)

namespace Exc

open Interior (certTimes certTimes_finite cert_after_le_before)

variable {Y : AxisZ} {p : History} {J : Set ℤ}

lemma first_exit (hy : Cutting Y) (hp : p.Valid Y none)
    (hi : p.start ∈ J) (hj : p.finish ∉ J) :
    ∃ t, p.first ≤ before t ∧ after t ≤ p.last ∧ p.site (after t) ∉ J ∧
      (p.restrict p.first (before t)).Confined none J := by
  rw [splice_start hy hp] at hi
  unfold History.finish at hj
  let A := {t ∈ certTimes p | p.site (after t) ∉ J}
  have he : A.Nonempty := by
    obtain ⟨t,ht,_,_,hs⟩ := (visits hy hp hp.1 hp.2.1
      ⟨le_rfl,hp.2.2.1,le_rfl⟩ (fun e => hj (e ▸ hi))).2
    exact ⟨t,ht,fun h => hj (hs ▸ h)⟩
  obtain ⟨t,ht⟩ := lower ((certTimes_finite p).subset (show A ⊆ _ from fun _ h => h.1)) he
  obtain ⟨hl,hr⟩ := Transfers.decision_bounds hp ht.1.1
  refine ⟨t,hl,hr,ht.1.2,?_⟩
  have hw : p.Within p.first (before t) := ⟨le_rfl,hl,(splice_before_lt_after t).le.trans hr⟩
  intro c hc
  rw [(hy.1 p none hp _ _ hp.1 (.inl rfl) hw).2 c hc.2]
  by_contra hn
  obtain ⟨s,hs,_,hd,he⟩ := (visits hy hp hp.1 hc.1
    ⟨le_rfl,hc.2.1,hc.2.2.trans hw.2.2⟩ (fun e => hn (e ▸ hi))).2
  exact (cert_after_le_before.mp (hd.trans hc.2.2)).not_ge
    (ht.2 ⟨hs,fun h => hn (he ▸ h)⟩)

lemma last_entry (hy : Cutting Y) (hp : p.Valid Y none)
    (hi : p.start ∉ J) (hj : p.finish ∈ J) :
    ∃ t, p.first ≤ before t ∧ after t ≤ p.last ∧ p.site (before t) ∉ J ∧
      (p.restrict (after t) p.last).Confined none J := by
  rw [splice_start hy hp] at hi
  unfold History.finish at hj
  let A := {t ∈ certTimes p | p.site (before t) ∉ J}
  have he : A.Nonempty := by
    obtain ⟨t,ht,_,_,hs⟩ := (visits hy hp hp.1 hp.2.1
      ⟨le_rfl,hp.2.2.1,le_rfl⟩ (fun e => hi (e.symm ▸ hj))).1
    exact ⟨t,ht,fun h => hi (hs ▸ h)⟩
  obtain ⟨t,ht⟩ := upper ((certTimes_finite p).subset (show A ⊆ _ from fun _ h => h.1)) he
  obtain ⟨hl,hr⟩ := Transfers.decision_bounds hp ht.1.1
  refine ⟨t,hl,hr,ht.1.2,?_⟩
  have hw : p.Within (after t) p.last := ⟨hl.trans (splice_before_lt_after t).le,hr,le_rfl⟩
  intro c hc
  rw [(hy.1 p none hp _ _ (.inr (.inl rfl)) hp.2.1 hw).2 c hc.2]
  by_contra hn
  obtain ⟨s,hs,hd,_,he⟩ := (visits hy hp hc.1 hp.2.1
    ⟨hw.1.trans hc.2.1,hc.2.2,le_rfl⟩ (fun e => hn (e.symm ▸ hj))).1
  exact (cert_after_le_before.mp (hc.2.1.trans hd)).not_ge
    (ht.2 ⟨hs,fun h => hn (he ▸ h)⟩)

end Exc

end TetrominoDeposition.Shells.Count

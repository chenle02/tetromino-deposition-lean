/-
Le Chen. The first and last decision between distinct sites. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ExcStep
public import TetrominoDeposition.Shells.Interior.BandChoice

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (splice_restrict splice_start splice_before_lt_after)

namespace Exc

open Interior (certTimes certTimes_finite certTimes_mem stamp_steps)

variable {Y : AxisZ} {p : History} {a c : Layer}

lemma post_form (hp : p.Valid Y none) (d : Decision) (hd : d ∈ p.steps) :
    d.post = after (time d.post) := by
  obtain ⟨_,_,_,_,hr⟩ := hp.2.2.2.2.1 d hd
  obtain ⟨_,_,_,_,he,_⟩ := Diameter.splice_required.mp hr
  rw [he]
  rfl

lemma visits (hy : Cutting Y) (hp : p.Valid Y none) (ha : IsLayer none a)
    (hc : IsLayer none c) (hw : p.Within a c) (hne : p.site a ≠ p.site c) :
    (∃ s ∈ certTimes p, a ≤ before s ∧ after s ≤ c ∧ p.site (before s) = p.site a) ∧
    (∃ t ∈ certTimes p, a ≤ before t ∧ after t ≤ c ∧ p.site (after t) = p.site c) := by
  let q := p.restrict a c
  obtain ⟨hq,hsite⟩ := hy.1 p none hp a c ha hc hw
  have hv : q.Valid Y none := hq.1
  have he : (certTimes q).Nonempty := by
    by_contra ho
    have hn : q.steps = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ hd =>
      ho ⟨_,certTimes_mem hd⟩
    have hi : q.start = q.finish := by
      simp [History.finish,History.site,History.word,hn,Cell.tracedSites]
    exact hne (hi.trans (hsite c ⟨hw.2.1,le_rfl⟩))
  have ht : certTimes q ⊆ certTimes p := by
    rintro _ ⟨d,hd,rfl⟩
    exact certTimes_mem (List.mem_filter.mp hd).1
  obtain ⟨s,hs⟩ := lower (certTimes_finite q) he
  obtain ⟨t,hg⟩ := upper (certTimes_finite q) he
  obtain ⟨hs₁,hs₂⟩ := Transfers.decision_bounds hv hs.1
  obtain ⟨ht₁,ht₂⟩ := Transfers.decision_bounds hv hg.1
  refine ⟨⟨s,ht hs.1,hs₁,hs₂,?_⟩,⟨t,ht hg.1,ht₁,ht₂,?_⟩⟩
  · have hs' : q.site (before s) = q.site a := by
      rw [History.site,History.site]
      rw [stamp_steps (x := before s) (y := a) _ ?_]
      intro d hd
      have h : ¬ d.post ≤ before s := by
        rw [post_form hv d hd,Interior.cert_after_le_before]
        exact (hs.2 (certTimes_mem hd)).not_gt
      exact iff_of_false h fun h' => h (h'.trans hs₁)
    exact (hsite (before s) ⟨hs₁,(splice_before_lt_after s).le.trans hs₂⟩).symm.trans
      (hs'.trans (hsite a ⟨le_rfl,hw.2.1⟩))
  · have ht' : q.site (after t) = q.site c := by
      rw [History.site,History.site]
      rw [stamp_steps (x := after t) (y := c) _ ?_]
      intro d hd
      have h : d.post ≤ after t := (post_form hv d hd).trans_le
        (Selected.after_mono (hg.2 (certTimes_mem hd)))
      exact iff_of_true h (h.trans ht₂)
    exact (hsite (after t) ⟨ht₁.trans (splice_before_lt_after t).le,ht₂⟩).symm.trans
      (ht'.trans (hsite c ⟨hw.2.1,le_rfl⟩))

end Exc

end TetrominoDeposition.Shells.Count

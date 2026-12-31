/-
Le Chen. Complete a replay, allowing a single launch of zero duration. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertFill

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Transfers

open Cell (AxisZ)
open Interior

variable {s t : ℝ} {p : History} {Y : AxisZ}

private lemma lift_instant (hp : Loose Y t t p) (hy : RegularAxis Y) (ht : t ∈ certTimes p) :
    p.Across Y none (before t) (after t) := by
  refine ⟨⟨?_,?_,?_,hp.order,?_,?_⟩,hp.first,hp.last⟩
  · rw [hp.first]
    exact .inl rfl
  · rw [hp.last]
    exact .inr (.inl rfl)
  · rw [hp.first,hp.last]
    exact (Diameter.splice_before_lt_after t).le
  · intro d hd
    obtain ⟨ha,he,hu,⟨i,e⟩,hz,hi,hl⟩ := hp.action d hd
    change i = _ at hi
    subst i
    exact ⟨ha,he.trans_le ((Selected.after_mono hu.2).trans_eq hp.last.symm),
      _,hp.first.trans_le (Selected.before_mono hu.1),
      Diameter.splice_required.mpr ⟨_,e,hl,rfl,he,hz⟩⟩
  · intro c r z hc hr hs
    obtain ⟨u,e,hu,rfl,rfl,rfl⟩ := Diameter.splice_required.mp hs
    have he := Diameter.splice_instant_eq (hp.first.symm.trans_le hc) (hr.trans_eq hp.last)
    subst u
    obtain ⟨d,hd,hd'⟩ := ht
    obtain ⟨_,he',_,z,hz,_,hl⟩ := hp.action d hd
    rw [hd'] at hl he'
    exact ⟨d,hd,he',hz.trans (congrArg some (Selected.launch_unique hy hl hu))⟩

lemma lift_fill (hp : Loose Y s t p) (hy : RegularAxis Y) (hs : s ∈ certTimes p) :
    ∃ q : History, q.Across Y none (before s) (after t) ∧ q.site = p.site ∧
      p.reward ≤ q.reward := by
  have hst : s ≤ t := by
    obtain ⟨d,hd,he⟩ := hs
    exact he.symm.trans_le (hp.action d hd).2.2.1.2
  rcases lt_or_eq_of_le hst with h|rfl
  · obtain ⟨q,hq,_,he,hv⟩ := hp.fill hy h
    exact ⟨q,hq,he,hv⟩
  · exact ⟨p,lift_instant hp hy hs,rfl,le_rfl⟩

end TetrominoDeposition.Shells.Transfers

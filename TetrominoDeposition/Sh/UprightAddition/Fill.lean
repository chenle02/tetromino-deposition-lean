/-
Le Chen. T:sh-order, I11c. Restore compulsory stays, including the one-launch case. Book,
Chapter 20. Adapts Shells.Interior.CertStay, CertFill and Shells.Transfers.LiftFill.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Payment

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Interior
variable {a b s t : ℝ} {p : History} {X Y : AxisZ}

lemma slip_points (A : Payment) (l : List Decision) (d : Decision) :
    ((slip d l).map A.points).sum = (l.map A.points).sum + A.points d := by
  induction l with
  | nil => simp [slip]
  | cons e l ih =>
    rw [slip]
    split <;> simp only [List.map_cons,List.sum_cons,ih] <;> omega

lemma slip_once (A : Payment) (h : Loose X a b p) (ht : t ∈ owed X a b p) :
    ∃ q, Loose X a b q ∧ q.start = p.start ∧ q.site = p.site ∧ A.total p ≤ A.total q ∧
      insert t (certTimes p) ⊆ certTimes q := by
  by_cases hm : t ∈ certTimes p
  · exact ⟨p,h,rfl,rfl,le_rfl,insert_subset hm Subset.rfl⟩
  obtain ⟨hi,e,he⟩ := ht
  let z := (p.site (before t),e)
  let d := stayAt t z
  let q := {p with steps := slip d p.steps}
  have hq : q.site = p.site := funext fun c => walkAt_slip p.steps p.start c d rfl
  have hd : d.Allowed := by
    change (0:ℤ) ∈ Graphical.readers (Cell.cell e)
    rw [(Cell.cell_data e).2.1]
    split <;> simp
  refine ⟨q,⟨h.first,h.last,ordered_slip h.order ?_,?_⟩,rfl,hq,?_,?_⟩
  · exact fun u hu hh => hm ⟨u,hu,congrArg time hh.symm⟩
  · intro u hu
    rw [hq]
    rcases (mem_slip d u p.steps).mp hu with rfl|hu
    · exact ⟨hd,rfl,hi,z,rfl,rfl,he⟩
    · exact h.action _ hu
  · change A.total p ≤ ((slip d p.steps).map A.points).sum
    rw [slip_points]
    exact le_add_of_nonneg_right (A.stay _ _)
  · intro s hs
    rcases hs with rfl|⟨u,hu,ht⟩
    · exact ⟨d,(mem_slip _ _ _).mpr (.inl rfl),rfl⟩
    · exact ⟨u,(mem_slip _ _ _).mpr (.inr hu),ht⟩

lemma slip_all (A : Payment) (h : Loose X a b p) (S : Finset ℝ) (hs : (↑S : Set ℝ) ⊆ owed X a b p) :
    ∃ q, Loose X a b q ∧ q.start = p.start ∧ q.site = p.site ∧ A.total p ≤ A.total q ∧
      (↑S : Set ℝ) ⊆ certTimes q := by
  induction S using Finset.induction_on with
  | empty => exact ⟨p,h,rfl,rfl,le_rfl,by simp⟩
  | @insert t S _ ih =>
    rw [Finset.coe_insert] at hs ⊢
    obtain ⟨ht,hs⟩ := insert_subset_iff.mp hs
    obtain ⟨r,hr,hs',he,hv,h₁⟩ := ih hs
    have ho : owed X a b r = owed X a b p := by rw [owed,he,owed]
    obtain ⟨q,hq,hq',he',hv',h₂⟩ := slip_once A hr (ho.symm ▸ ht)
    exact ⟨q,hq,hq'.trans hs',he'.trans he,hv.trans hv',(insert_subset_insert h₁).trans h₂⟩

lemma fill (A : Payment) (h : Loose X a b p) (hx : RegularAxis X) (hab : a < b) :
    ∃ q : History, q.Across X none (before a) (after b) ∧ q.start = p.start ∧ q.site = p.site ∧
      A.total p ≤ A.total q := by
  have hf := owed_finite (a := a) (b := b) hx p
  obtain ⟨q,hq,hs,he,hv,h₁⟩ := slip_all A h hf.toFinset (by rw [hf.coe_toFinset])
  have ho : owed X a b q = owed X a b p := by rw [owed,he,owed]
  rw [hf.coe_toFinset] at h₁
  exact ⟨q,hq.complete hx hab (ho.symm ▸ h₁),hs,he,hv⟩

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

lemma lift_fill (A : Payment) (hp : Loose Y s t p) (hy : RegularAxis Y) (hs : s ∈ certTimes p) :
    ∃ q : History, q.Across Y none (before s) (after t) ∧ q.site = p.site ∧
      A.total p ≤ A.total q := by
  have hst : s ≤ t := by
    obtain ⟨d,hd,he⟩ := hs
    exact he.symm.trans_le (hp.action d hd).2.2.1.2
  rcases lt_or_eq_of_le hst with h|rfl
  · obtain ⟨q,hq,_,he,hv⟩ := fill A hp hy h
    exact ⟨q,hq,he,hv⟩
  · exact ⟨p,lift_instant hp hy hs,rfl,le_rfl⟩

end TetrominoDeposition.Sh.A3

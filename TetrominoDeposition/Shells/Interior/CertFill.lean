/-
Le Chen. Complete every missing decision with a stay of reward one. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertFinite

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

variable {a b t : ℝ} {p : History} {X : AxisZ}

lemma Loose.slip_once (h : Loose X a b p) (ht : t ∈ owed X a b p) :
    ∃ q, Loose X a b q ∧ q.start = p.start ∧ q.site = p.site ∧ p.reward ≤ q.reward ∧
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
  have hr : d.reward = 1 := by
    change Graphical.weight (Cell.cell e) 0 0 = 1
    rw [(Cell.cell_data e).2.2 0 hd,ite_eq_left rfl]
  refine ⟨q,⟨h.first,h.last,ordered_slip h.order ?_,?_⟩,rfl,hq,?_,?_⟩
  · exact fun u hu hh => hm ⟨u,hu,congrArg time hh.symm⟩
  · intro u hu
    rw [hq]
    rcases (mem_slip d u p.steps).mp hu with rfl|hu
    · exact ⟨hd,rfl,hi,z,rfl,rfl,he⟩
    · exact h.action _ hu
  · change p.reward ≤ ((slip d p.steps).map Decision.reward).sum
    rw [slip_reward,hr]
    exact Int.le_add_one le_rfl
  · intro s hs
    rcases hs with rfl|⟨u,hu,ht⟩
    · exact ⟨d,(mem_slip _ _ _).mpr (.inl rfl),rfl⟩
    · exact ⟨u,(mem_slip _ _ _).mpr (.inr hu),ht⟩

lemma Loose.slip_all (h : Loose X a b p) (S : Finset ℝ) (hs : (↑S : Set ℝ) ⊆ owed X a b p) :
    ∃ q, Loose X a b q ∧ q.start = p.start ∧ q.site = p.site ∧ p.reward ≤ q.reward ∧
      (↑S : Set ℝ) ⊆ certTimes q := by
  induction S using Finset.induction_on with
  | empty => exact ⟨p,h,rfl,rfl,le_rfl,by simp⟩
  | @insert t S _ ih =>
    rw [Finset.coe_insert] at hs ⊢
    obtain ⟨ht,hs⟩ := insert_subset_iff.mp hs
    obtain ⟨r,hr,hs',he,hv,h₁⟩ := ih hs
    have ho : owed X a b r = owed X a b p := by rw [owed,he,owed]
    obtain ⟨q,hq,hq',he',hv',h₂⟩ := hr.slip_once (ho.symm ▸ ht)
    exact ⟨q,hq,hq'.trans hs',he'.trans he,hv.trans hv',(insert_subset_insert h₁).trans h₂⟩

lemma Loose.fill (h : Loose X a b p) (hx : RegularAxis X) (hab : a < b) :
    ∃ q : History, q.Across X none (before a) (after b) ∧ q.start = p.start ∧ q.site = p.site ∧
      p.reward ≤ q.reward := by
  have hf := owed_finite (a := a) (b := b) hx p
  obtain ⟨q,hq,hs,he,hv,h₁⟩ := h.slip_all hf.toFinset (by rw [hf.coe_toFinset])
  have ho : owed X a b q = owed X a b p := by rw [owed,he,owed]
  rw [hf.coe_toFinset] at h₁
  exact ⟨q,hq.complete hx hab (ho.symm ▸ h₁),hs,he,hv⟩

end TetrominoDeposition.Shells.Interior

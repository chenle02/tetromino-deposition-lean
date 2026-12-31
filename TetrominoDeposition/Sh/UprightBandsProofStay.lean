/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. A moved launch
keeps its reward. Additional required stays have zero displacement and pay four. Adapted from
Shells.Interior, CertRetime, CertStay, CertFill.
-/
module

public import TetrominoDeposition.Sh.UprightBandsProofPrices
public import TetrominoDeposition.Shells.Interior.CertFill
public import TetrominoDeposition.Shells.Interior.CertRetime

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarBand

open Cell (AxisZ)

lemma replay_reward (f : ℝ → ℝ) (p : History) : Bar.historyReward (replay f p) = Bar.historyReward p := by
  simp only [Bar.historyReward,replay,List.map_map]
  rfl

lemma slip_reward (l : List Decision) (d : Decision) :
    ((slip d l).map Bar.actionReward).sum = (l.map Bar.actionReward).sum + Bar.actionReward d := by
  induction l with
  | nil => simp [slip]
  | cons e l ih =>
    rw [slip]
    split <;> simp only [List.map_cons,List.sum_cons,ih] <;> omega

variable {a b t : ℝ} {p : History} {X : AxisZ}

lemma slip_once (h : Loose X a b p) (ht : t ∈ owed X a b p) :
    ∃ q, Loose X a b q ∧ q.start = p.start ∧ q.site = p.site ∧ Bar.historyReward p ≤ Bar.historyReward q ∧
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
  have hr : Bar.actionReward d = 4 := by
    change Graphical.weight (1,e) 0 0 = 4
    cases e <;> decide
  refine ⟨q,⟨h.first,h.last,ordered_slip h.order ?_,?_⟩,rfl,hq,?_,?_⟩
  · exact fun u hu hh => hm ⟨u,hu,congrArg time hh.symm⟩
  · intro u hu
    rw [hq]
    rcases (mem_slip d u p.steps).mp hu with rfl|hu
    · exact ⟨hd,rfl,hi,z,rfl,rfl,he⟩
    · exact h.action _ hu
  · change Bar.historyReward p ≤ ((slip d p.steps).map Bar.actionReward).sum
    rw [slip_reward,hr]
    exact le_add_of_nonneg_right (by decide : (0:ℤ) ≤ 4)
  · intro s hs
    rcases hs with rfl|⟨u,hu,ht⟩
    · exact ⟨d,(mem_slip _ _ _).mpr (.inl rfl),rfl⟩
    · exact ⟨u,(mem_slip _ _ _).mpr (.inr hu),ht⟩

lemma slip_all (h : Loose X a b p) (S : Finset ℝ) (hs : (↑S : Set ℝ) ⊆ owed X a b p) :
    ∃ q, Loose X a b q ∧ q.start = p.start ∧ q.site = p.site ∧ Bar.historyReward p ≤ Bar.historyReward q ∧
      (↑S : Set ℝ) ⊆ certTimes q := by
  induction S using Finset.induction_on with
  | empty => exact ⟨p,h,rfl,rfl,le_rfl,by simp⟩
  | @insert t S _ ih =>
    rw [Finset.coe_insert] at hs ⊢
    obtain ⟨ht,hs⟩ := insert_subset_iff.mp hs
    obtain ⟨r,hr,hs',he,hv,h₁⟩ := ih hs
    have ho : owed X a b r = owed X a b p := by rw [owed,he,owed]
    obtain ⟨q,hq,hq',he',hv',h₂⟩ := slip_once hr (ho.symm ▸ ht)
    exact ⟨q,hq,hq'.trans hs',he'.trans he,hv.trans hv',(insert_subset_insert h₁).trans h₂⟩

lemma fill (h : Loose X a b p) (hx : RegularAxis X) (hab : a < b) :
    ∃ q : History, q.Across X none (before a) (after b) ∧ q.start = p.start ∧ q.site = p.site ∧
      Bar.historyReward p ≤ Bar.historyReward q := by
  have hf := owed_finite (a := a) (b := b) hx p
  obtain ⟨q,hq,hs,he,hv,h₁⟩ := slip_all h hf.toFinset (by rw [hf.coe_toFinset])
  have ho : owed X a b q = owed X a b p := by rw [owed,he,owed]
  rw [hf.coe_toFinset] at h₁
  exact ⟨q,hq.complete hx hab (ho.symm ▸ h₁),hs,he,hv⟩

end TetrominoDeposition.Shells.Interior.BarBand

/-
Le Chen. Square V.3. Insert missing stays with no loss of step count or occupied sites. Book,
Chapter 20. Adapted from Shells.Interior.{CertFill} for the square payoff.
-/
module

public import TetrominoDeposition.Sh.PanelBands.Base
public import TetrominoDeposition.Shells.Interior.CertFill

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.PanelBands

open Cell (AxisZ)
open Shells Shells.Interior

private lemma slip_size (d : Decision) (l : List Decision) :
    (slip d l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons e l h =>
    rw [slip]
    split <;> simp [h]

variable {a b t : ℝ} {p : History} {X : AxisZ}

lemma square_slip_once (h : Loose X a b p) (ht : t ∈ owed X a b p) :
    ∃ q, Loose X a b q ∧ q.start = p.start ∧ q.site = p.site ∧ p.steps.length ≤ q.steps.length ∧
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
  · change p.steps.length ≤ (slip d p.steps).length
    rw [slip_size]
    exact Nat.le_succ _
  · intro s hs
    rcases hs with rfl|⟨u,hu,ht⟩
    · exact ⟨d,(mem_slip _ _ _).mpr (.inl rfl),rfl⟩
    · exact ⟨u,(mem_slip _ _ _).mpr (.inr hu),ht⟩

lemma square_slip_all (h : Loose X a b p) (S : Finset ℝ) (hs : (↑S : Set ℝ) ⊆ owed X a b p) :
    ∃ q, Loose X a b q ∧ q.start = p.start ∧ q.site = p.site ∧ p.steps.length ≤ q.steps.length ∧
      (↑S : Set ℝ) ⊆ certTimes q := by
  induction S using Finset.induction_on with
  | empty => exact ⟨p,h,rfl,rfl,le_rfl,by simp⟩
  | @insert t S _ ih =>
    rw [Finset.coe_insert] at hs ⊢
    obtain ⟨ht,hs⟩ := insert_subset_iff.mp hs
    obtain ⟨r,hr,hs',he,hv,h₁⟩ := ih hs
    have ho : owed X a b r = owed X a b p := by rw [owed,he,owed]
    obtain ⟨q,hq,hq',he',hv',h₂⟩ := square_slip_once hr (ho.symm ▸ ht)
    exact ⟨q,hq,hq'.trans hs',he'.trans he,hv.trans hv',(insert_subset_insert h₁).trans h₂⟩

lemma square_fill (h : Loose X a b p) (hx : RegularAxis X) (hab : a < b) :
    ∃ q : History, q.Across X none (before a) (after b) ∧ q.start = p.start ∧ q.site = p.site ∧
      p.steps.length ≤ q.steps.length := by
  have hf := owed_finite (a := a) (b := b) hx p
  obtain ⟨q,hq,hs,he,hv,h₁⟩ := square_slip_all h hf.toFinset (by rw [hf.coe_toFinset])
  have ho : owed X a b q = owed X a b p := by rw [owed,he,owed]
  rw [hf.coe_toFinset] at h₁
  exact ⟨q,hq.complete hx hab (ho.symm ▸ h₁),hs,he,hv⟩

end TetrominoDeposition.Sh.PanelBands

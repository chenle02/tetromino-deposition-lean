/-
Le Chen. T:sh-order, I12e. Split at both faces with additive upright reward. Adapted from
Exchange.WindowsNear. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofSteps

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange.Windows (restrict_twice after_before zero_after plain_steps rest_across)

variable {X : Cell.AxisZ} {o : ZeroOption} {m n : Layer} {i j : ℤ} {p q : History} {u : ℝ}

lemma two_pieces (hp : p.Valid X o) (hm : p.On o m) :
    pay p = pay (p.restrict p.first m) + pay (p.restrict m p.last) :=
  (congrArg pay ((CuttingPlanarity.cutting X).2.1 p o hp m hm)).symm.trans (pay_join _ _)

lemma three_pieces (hp : p.Valid X o) (hm : p.On o m) (hn : p.On o n) (h : m ≤ n) :
    pay p = pay (p.restrict p.first m) + pay (p.restrict m n) +
      pay (p.restrict n p.last) := by
  obtain ⟨b1,-⟩ := (CuttingPlanarity.cutting X).1 p o hp _ _ hm.1 hp.2.1 ⟨hm.2.1,hm.2.2,le_rfl⟩
  have h2 := two_pieces b1.1 (m := n) ⟨hn.1,h,hn.2.2⟩
  change pay (p.restrict m p.last) = pay ((p.restrict m p.last).restrict m n) +
    pay ((p.restrict m p.last).restrict n p.last) at h2
  rw [restrict_twice hp hm.1 hp.2.1 hm.2.1 le_rfl h hn.2.2 le_rfl,
    restrict_twice hp hm.1 hp.2.1 hm.2.1 h hn.2.2 le_rfl le_rfl] at h2
  rw [two_pieces hp hm,h2,add_assoc]

lemma empty_history (h : p.steps = []) : p.finish = p.start ∧ pay p = 0 := by
  simp [History.finish,History.site,History.word,pay,Bar.historyReward,h,Cell.tracedSites]

/-- A continuation from the near side is one from the far side, with the same score. -/
lemma far_side (hu : 0 < u) (hp : Endpoints X none (before 0) (before u) i j p) :
    ∃ q, Endpoints X none (Shells.after 0) (before u) i j q ∧ pay q = pay p := by
  obtain ⟨hv,rfl,rfl⟩ := hp
  have ho : p.On none (Shells.after 0) :=
    ⟨.inr (.inl rfl),hv.2.1 ▸ zero_after.le,hv.2.2 ▸ after_before.mpr hu⟩
  have cA := (CuttingPlanarity.cutting X).1
  obtain ⟨a1,s1⟩ := cA p none hv.1 _ _ hv.1.1 ho.1 ⟨le_rfl,ho.2.1,ho.2.2⟩
  obtain ⟨a2,s2⟩ := cA p none hv.1 _ _ ho.1 hv.1.2.1 ⟨ho.2.1,ho.2.2,le_rfl⟩
  obtain ⟨e1,e2⟩ := empty_history (plain_steps (hv.2.1 ▸ a1))
  have e3 : p.site (Shells.after 0) = p.start := by
    rw [← s1 _ ⟨ho.2.1,le_rfl⟩]
    rw [hv.2.1]
    refine e1.trans ?_
    change p.site (before 0) = p.start
    rw [← hv.2.1]
    exact CuttingPlanarity.site_initial hv.1
  refine ⟨_,⟨hv.2.2 ▸ a2,e3,s2 _ ⟨ho.2.2,le_rfl⟩⟩,?_⟩
  have := two_pieces hv.1 ho
  rw [hv.2.1,e2,zero_add] at this
  exact this.symm

lemma near_side (hq : Endpoints X none (Shells.after 0) (before u) i j q) :
    ∃ p k, Endpoints X none (before 0) (before u) i k p ∧ pay p = pay q := by
  obtain ⟨hv,rfl,-⟩ := hq
  have h0 := rest_across X q.start
  obtain ⟨j1,-,-,-⟩ := (CuttingPlanarity.cutting X).2.2 _ _ none h0.1 hv.1 hv.2.1.symm
    (empty_history rfl).1
  refine ⟨_,_,⟨⟨j1.1,j1.2.1,j1.2.2.trans hv.2.2⟩,rfl,rfl⟩,?_⟩
  rw [pay_join,(empty_history rfl).2,zero_add]

end TetrominoDeposition.Sh.Upright.Windows

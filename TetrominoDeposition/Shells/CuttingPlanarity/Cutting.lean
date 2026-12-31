/-
Le Chen. Cutting for all options and layers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Join
public import TetrominoDeposition.Shells.CuttingPlanarity.Restrict

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.CuttingPlanarity

open Graphical

variable {X : Cell.AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}

lemma recover_left (hp : p.Valid X o) (hq : q.Valid X o) (h : p.last = q.first) :
    (p.join q).restrict p.first p.last = p := by
  let f := fun d : Decision => decide (p.first < d.post ∧ d.post ≤ p.last)
  have el : p.steps.filter f = p.steps := List.filter_eq_self.mpr fun _ hd =>
    decide_eq_true (step_bounds hp hd)
  have er : q.steps.filter f = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d hd
    simp [f,(h.trans_lt (step_bounds hq hd).1).not_ge]
  have hs := (join_left hp hq h hp.2.2.1).trans (site_initial hp)
  change History.mk _ _ ((p.join q).site p.first) ((p.steps ++ q.steps).filter f) = p
  rw [hs,List.filter_append,el,er,List.append_nil]

lemma recover_right (hp : p.Valid X o) (hq : q.Valid X o) (h : p.last = q.first)
    (he : p.finish = q.start) : (p.join q).restrict q.first q.last = q := by
  let f := fun d : Decision => decide (q.first < d.post ∧ d.post ≤ q.last)
  have er : q.steps.filter f = q.steps := List.filter_eq_self.mpr fun _ hd =>
    decide_eq_true (step_bounds hq hd)
  have el : p.steps.filter f = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d hd
    simp [f,((step_bounds hp hd).2.trans_eq h).not_gt]
  have hs := (join_right hp hq h he le_rfl).trans (site_initial hq)
  change History.mk _ _ ((p.join q).site q.first) ((p.steps ++ q.steps).filter f) = q
  rw [hs,List.filter_append,el,er,List.nil_append]

lemma cutting (X : Cell.AxisZ) : Cutting X := by
  refine ⟨fun _ _ hp _ _ ha hb hw =>
    ⟨restrict_across hp ha hb hw,fun _ hc => site_piece hp.2.2.2.1 hc⟩,
    fun _ _ hp c _ => join_split hp c,?_⟩
  intro p q o hp hq h he
  refine ⟨join_across hp hq h he,?_,recover_left hp hq h,recover_right hp hq h he⟩
  simp [History.reward,History.join]

end TetrominoDeposition.Shells.CuttingPlanarity

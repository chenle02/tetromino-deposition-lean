/-
Le Chen. Both endpoint conventions for a valid history. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Prefix

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.CuttingPlanarity

open Graphical

variable {X : Cell.AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}
variable {d : Decision}

lemma step_bounds (hp : p.Valid X o) (hd : d ∈ p.steps) :
    p.first < d.post ∧ d.post ≤ p.last := by
  obtain ⟨_,hb,_,ha,hr⟩ := hp.2.2.2.2.1 d hd
  exact ⟨ha.trans_lt (required_gap hr).2.2.1,hb⟩

lemma step_layer (hp : p.Valid X o) (hd : d ∈ p.steps) : IsLayer o d.post := by
  obtain ⟨_,_,_,_,hr⟩ := hp.2.2.2.2.1 d hd
  exact (required_gap hr).2.1

lemma past_full (hp : p.Valid X o) (hc : p.last ≤ c) : past p.steps c = p.steps :=
  List.filter_eq_self.mpr fun _ hd => decide_eq_true ((step_bounds hp hd).2.trans hc)

lemma past_empty (hp : p.Valid X o) (hc : c ≤ p.first) : past p.steps c = [] :=
  List.filter_eq_nil_iff.mpr fun _ hd => by
    simp only [decide_eq_true_eq]
    exact (hc.trans_lt (step_bounds hp hd).1).not_ge

lemma site_initial (hp : p.Valid X o) : p.site p.first = p.start := by
  rw [site_delta hp.2.2.2.1,past_empty hp le_rfl]
  simp [delta]

lemma finish_delta (hp : p.Valid X o) : p.finish = p.start + delta p.steps := by
  rw [History.finish, site_delta hp.2.2.2.1,past_full hp le_rfl]

end TetrominoDeposition.Shells.CuttingPlanarity

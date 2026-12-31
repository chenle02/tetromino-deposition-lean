/-
Le Chen. Positions on every layer of a restriction. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Prefix

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.CuttingPlanarity

open Graphical

variable {X : Cell.AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}

lemma mem_piece {d : Decision} :
    d ∈ (p.restrict a b).steps ↔ d ∈ p.steps ∧ a < d.post ∧ d.post ≤ b := by
  simp [History.restrict]

lemma piece_ordered (hs : Ordered p.steps) : Ordered (p.restrict a b).steps :=
  List.Pairwise.filter _ hs

lemma past_piece (hs : Ordered p.steps) (hc : c ∈ Icc a b) :
    past p.steps a ++ past (p.restrict a b).steps c = past p.steps c := by
  have h := congrArg (fun l => past l c) (split_steps hs a)
  have ea : past (past p.steps a) c = past p.steps a := by
    refine List.filter_eq_self.mpr ?_
    intro d hd
    exact decide_eq_true ((of_decide_eq_true (List.mem_filter.mp hd).2).trans hc.1)
  have eb : past (later p.steps a) c = past (p.restrict a b).steps c := by
    unfold past later History.restrict
    simp only [List.filter_filter]
    apply List.filter_congr
    intro d _
    by_cases hdc : d.post ≤ c
    · simp [hdc,hdc.trans hc.2]
    · simp [hdc]
  change past (past p.steps a ++ later p.steps a) c = _ at h
  rw [show past (past p.steps a ++ later p.steps a) c =
    past (past p.steps a) c ++ past (later p.steps a) c from List.filter_append _ _,ea,eb] at h
  exact h

lemma site_piece (hs : Ordered p.steps) (hc : c ∈ Icc a b) :
    (p.restrict a b).site c = p.site c := by
  rw [site_delta (piece_ordered hs)]
  change p.site a + _ = _
  rw [site_delta hs,site_delta hs,← past_piece hs hc,delta_append,add_assoc]

end TetrominoDeposition.Shells.CuttingPlanarity

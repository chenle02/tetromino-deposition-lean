/-
Le Chen. Replace the middle path and retain the two exterior histories. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.RallyNested

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Rally

variable {X : AxisZ} {p q r : History} {u a b v : Layer}

lemma join_three (h : Cutting X)
    (hp : p.Across X none u a) (hq : q.Across X none a b) (hr : r.Across X none b v)
    (hi : p.finish = q.start) (hj : q.finish = r.start) :
    ∃ w : History, w.Across X none u v ∧ w.start = p.start ∧ w.finish = r.finish ∧
      w.reward = p.reward + q.reward + r.reward ∧
      w.restrict u a = p ∧ w.restrict a b = q ∧ w.restrict b v = r := by
  obtain ⟨hpq,hfin,h₁,h₂⟩ := join_keep h hp hq hi
  obtain ⟨hw,hf,h₃,h₄⟩ := join_keep h hpq hr (hfin.trans hj)
  have hwin := within hw le_rfl (ordered hpq) (ordered hr)
  have hn {c d : Layer} (hc : c ∈ Icc u b) (hd : d ≤ b) :=
    nested h hw.1 (start_layer hpq) (end_layer hpq) hwin hc hd
  refine ⟨_,hw,rfl,hf,by rw [splice_join_reward,splice_join_reward],?_,?_,h₄⟩
  · rw [← hn (c := u) ⟨le_rfl,ordered hpq⟩ (ordered hq),h₃,h₁]
  · rw [← hn (c := a) ⟨ordered hp,ordered hq⟩ (le_refl b),h₃,h₂]

lemma replace_middle (h : Cutting X) (hp : p.Across X none u v) (hw : p.Within a b)
    (hq : q.Across X none a b) (hi : q.start = p.site a) (hj : q.finish = p.site b) :
    ∃ w : History, w.Across X none u v ∧ w.start = p.start ∧ w.finish = p.finish ∧
      w.reward = p.reward - (p.restrict a b).reward + q.reward ∧
      w.restrict u a = p.restrict u a ∧ w.restrict a b = q ∧
      w.restrict b v = p.restrict b v := by
  have ha := start_layer hq
  have hb := end_layer hq
  obtain ⟨hl,h₁,h₂,hr,h₃,h₄⟩ := splice_outer h hp ha hb hw
  obtain ⟨w,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ :=
    join_three h hl hq hr (h₂.trans hi.symm) (hj.trans h₃.symm)
  refine ⟨w,h₅,h₆.trans h₁,h₇.trans h₄,?_,?_,h₁₀,?_⟩
  · rw [h₈,splice_reward h hp.1 ha hb hw]
    omega
  · rwa [hp.2.1] at h₉
  · rwa [hp.2.2] at h₁₁

end Rally

end TetrominoDeposition.Shells.Selected

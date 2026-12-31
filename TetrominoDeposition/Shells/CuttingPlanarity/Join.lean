/-
Le Chen. A join misses no action at its common layer. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.JoinSites

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.CuttingPlanarity

open Graphical

variable {X : Cell.AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}

lemma join_across (hp : p.Valid X o) (hq : q.Valid X o) (h : p.last = q.first)
    (he : p.finish = q.start) : (p.join q).Across X o p.first q.last := by
  have hl := hp.2.2.1.trans_eq h
  have hr := h.trans_le hq.2.2.1
  refine ⟨⟨hp.1,hq.2.1,hl.trans hq.2.2.1,join_ordered hp hq h,?_,?_⟩,rfl,rfl⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨had,hb,c,hc,hu⟩ := hp.2.2.2.2.1 d hd
      refine ⟨had,hb.trans hr,c,hc,?_⟩
      rw [join_left hp hq h ((required_gap hu).2.2.1.le.trans hb)]
      exact hu
    · obtain ⟨had,hb,c,hc,hu⟩ := hq.2.2.2.2.1 d hd
      refine ⟨had,hb,c,hl.trans hc,?_⟩
      rw [join_right hp hq h he hc]
      exact hu
  · intro x y z hx hy hu
    rcases le_or_gt y p.last with le | lt
    · rw [join_left hp hq h ((required_gap hu).2.2.1.le.trans le)] at hu
      obtain ⟨d,hd,e⟩ := hp.2.2.2.2.2 x y z hx le hu
      exact ⟨d,List.mem_append.mpr (.inl hd),e⟩
    · have hx' : q.first ≤ x := h.symm.trans_le (le_of_not_gt fun e =>
        lt.not_ge ((required_gap hu).2.2.2 _ hp.2.1 e))
      rw [join_right hp hq h he hx'] at hu
      obtain ⟨d,hd,e⟩ := hq.2.2.2.2.2 x y z hx' hy hu
      exact ⟨d,List.mem_append.mpr (.inr hd),e⟩

end TetrominoDeposition.Shells.CuttingPlanarity

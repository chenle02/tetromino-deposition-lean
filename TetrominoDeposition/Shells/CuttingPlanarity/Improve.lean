/-
Le Chen. A one-sided improvement preserving the entire earlier trace. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Reversal
public import TetrominoDeposition.Shells.CuttingPlanarity.Prefer
public import TetrominoDeposition.Shells.CuttingPlanarity.Exchange

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.CuttingPlanarity

open Graphical

variable {X : Cell.AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}
variable {right : Bool} {initial other : ℤ → ℝ → Prop} {terminal : ℤ → WithBot ℝ}

lemma meet_symm (h : p.MeetsAt q o c) : q.MeetsAt p o c := ⟨h.2.1,h.1,h.2.2.symm⟩

lemma prefer_start (hp : p.Across X none a b) (hq : q.Across X none a b)
    (h : if right then p.start < q.start else q.start < p.start) :
    Prefer right a b p q := by
  have ep : p.site a = p.start := by rw [← hp.2.1,site_initial hp.1]
  have eq : q.site a = q.start := by rw [← hq.2.1,site_initial hq.1]
  refine ⟨a,hp.2.1 ▸ hp.1.1,⟨le_rfl,hp.2.1.symm.trans_le (hp.1.2.2.1.trans_eq hp.2.2)⟩,
    ?_,fun _ _ hd lt => (lt.not_ge hd.1).elim⟩
  rwa [ep,eq]

lemma prefer_switch (hp : p.Across X none a b) (hq : q.Across X none a b)
    {t : ℝ} (ht : t ≠ 0) (ha : a ≤ before t) (hb : after t ≤ b)
    (hm : p.MeetsAt q none (before t))
    (h : if right then p.site (after t) < q.site (after t)
      else q.site (after t) < p.site (after t)) :
    Prefer right a b p ((p.restrict a (before t)).join (q.restrict (before t) b)) := by
  obtain ⟨_,_,_,hl,hr⟩ := meet_join (cutting X) hp hq hm
  refine ⟨after t,post_layer _ _,⟨ha.trans (pre_lt_post t).le,hb⟩,?_,?_⟩
  · rwa [hr _ ⟨(pre_lt_post t).le,hb⟩]
  · intro d hd hw lt
    have hle : d ≤ before t :=
      le_of_not_gt fun e => lt.not_ge (ordinary_adjacent ht hd e)
    exact (hl _ ⟨hw.1,hle⟩).symm

end TetrominoDeposition.Shells.CuttingPlanarity

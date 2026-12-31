/-
Le Chen. At a single active anchor strict reversal requires a common pre-site. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Jump
public import TetrominoDeposition.Shells.CuttingPlanarity.Witness

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.CuttingPlanarity

open Graphical

variable {X : Cell.AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}

lemma meet_of_flip (hX : RegularAxis X) (hp : p.Valid X none) (hq : q.Valid X none)
    {t : ℝ} (h : p.site (before t) ≤ q.site (before t))
    (h' : q.site (after t) < p.site (after t)) : p.site (before t) = q.site (before t) := by
  by_cases e : p.site (before t) = p.site (after t)
  · by_cases f : q.site (before t) = q.site (after t)
    · omega
    obtain ⟨_,_,hl,_⟩ := change_launch hq f
    omega
  obtain ⟨i,hi,_,hu⟩ := change_launch hp e
  by_cases f : q.site (before t) = q.site (after t)
  · omega
  obtain ⟨j,hj,_⟩ := change_launch hq f
  exact (launch_unique hX hi hj).1

lemma union_launch (hp : p.Across X none a b) (hq : q.Across X none a b)
    {d : Decision} (hd : d ∈ unionSteps p q) :
    ∃ t : ℝ, t ≠ 0 ∧ a ≤ before t ∧ d.post = after t := by
  rcases List.mem_append.mp hd with hm | hm
  · obtain ⟨t,_,h,he,_,hl,_⟩ := ordinary_step hp.1 hm
    exact ⟨t,launch_ne_zero hl,hp.2.1.symm.trans_le h,he⟩
  · obtain ⟨t,_,h,he,_,hl,_⟩ := ordinary_step hq.1 hm
    exact ⟨t,launch_ne_zero hl,hq.2.1.symm.trans_le h,he⟩

lemma meets (hp : p.Across X none a b) (hq : q.Across X none a b)
    (hc : IsLayer none c) (hw : c ∈ Icc a b) (he : p.site c = q.site c) :
    p.MeetsAt q none c :=
  ⟨⟨hc,hp.2.1.trans_le hw.1,hw.2.trans_eq hp.2.2.symm⟩,
    ⟨hc,hq.2.1.trans_le hw.1,hw.2.trans_eq hq.2.2.symm⟩,he⟩

end TetrominoDeposition.Shells.CuttingPlanarity

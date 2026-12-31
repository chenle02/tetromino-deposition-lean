/-
Le Chen. Restriction preserves required steps and the two pieces recover the list. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Bounds
public import TetrominoDeposition.Shells.CuttingPlanarity.Slice

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.CuttingPlanarity

open Graphical

variable {X : Cell.AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}

lemma restrict_across (hp : p.Valid X o) (ha : IsLayer o a) (hb : IsLayer o b)
    (hw : p.Within a b) : (p.restrict a b).Across X o a b := by
  obtain ⟨hpa,hab,hbp⟩ := hw
  obtain ⟨_,_,_,hs,real,all⟩ := hp
  refine ⟨⟨ha,hb,hab,piece_ordered hs,?_,?_⟩,rfl,rfl⟩
  · intro d hd
    obtain ⟨hm,hl,hr⟩ := mem_piece.mp hd
    obtain ⟨hallow,_,x,_,hreq⟩ := real d hm
    obtain ⟨_,_,hxd,gap⟩ := required_gap hreq
    have hax : a ≤ x := le_of_not_gt fun e => hl.not_ge (gap a ha e)
    refine ⟨hallow,hr,x,hax,?_⟩
    rw [site_piece hs ⟨hax,hxd.le.trans hr⟩]
    exact hreq
  · intro x y z hx hy hreq
    change a ≤ x at hx
    change y ≤ b at hy
    have hxy := (required_gap hreq).2.2.1
    rw [site_piece hs ⟨hx,hxy.le.trans hy⟩] at hreq
    obtain ⟨d,hd,he,hz⟩ := all x y z (hpa.trans hx) (hy.trans hbp) hreq
    exact ⟨d,mem_piece.mpr ⟨hd,(hx.trans_lt hxy).trans_eq he.symm,he.trans_le hy⟩,he,hz⟩

lemma join_split (hp : p.Valid X o) (c : Layer) :
    (p.restrict p.first c).join (p.restrict c p.last) = p := by
  have e₁ : (p.restrict p.first c).steps = past p.steps c := by
    refine List.filter_congr ?_
    intro d hd
    simp [(step_bounds hp hd).1]
  have e₂ : (p.restrict c p.last).steps = later p.steps c := by
    refine List.filter_congr ?_
    intro d hd
    simp [(step_bounds hp hd).2]
  unfold History.join
  rw [e₁,e₂,split_steps hp.2.2.2.1]
  change History.mk p.first p.last (p.site p.first) p.steps = p
  rw [site_initial hp]

end TetrominoDeposition.Shells.CuttingPlanarity

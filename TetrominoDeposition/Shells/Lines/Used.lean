/-
Le Chen. A path that uses an added launch, by a jump or by a stay, is at its site when it
comes. So its used launches can be listed. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Hits
public import TetrominoDeposition.Shells.Count.LateUses

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)

variable {X Y : AxisZ} {N : Set (ℝ × Tag)} {p : History} {w : ℝ × Tag}

theorem hit_of_uses (hp : p.Valid Y none) (hw : w ∈ N) (hu : p.Uses w.1 w.2) : Hit N p w := by
  obtain ⟨d,hd,ht,hz⟩ := hu
  have hb := Selected.action_before hp d hd
  have hf := Count.Exc.post_form hp d hd
  obtain ⟨-,hl,_,_,hr⟩ := hp.2.2.2.2.1 d hd
  obtain ⟨s,e,_,rfl,hpost,htag⟩ := Diameter.splice_required.mp hr
  have hs : s = w.1 := by rw [← ht,hpost]; rfl
  subst hs
  rw [ht] at hb hf
  refine ⟨hw,hb.1.2.1,hf.symm.trans_le hl,?_⟩
  exact congrArg Prod.fst (Option.some.inj (htag.symm.trans hz))

/-- The list of used launches of a path that uses one. -/
theorem More.listed_uses (h : More X Y N) (hp : p.Valid Y none)
    (hu : ∃ w ∈ N, p.Uses w.1 w.2) : ∃ n q, Listed N p n q := by
  obtain ⟨w,hw,hu⟩ := hu
  exact h.listed (hit_of_uses hp hw hu)

end TetrominoDeposition.Shells.Lines

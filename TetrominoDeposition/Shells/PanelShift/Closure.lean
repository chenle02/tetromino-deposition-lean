/-
Le Chen. Moving an ordinary panel between matching launch windows. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.PanelShift.Validity

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells

open Cell (AxisZ)
open Diameter (panel)
open PanelShift

theorem panelShift : PanelShift := by
  intro X Y a b t _ h p hp
  let r := b-a
  have hr : a+r=b := add_sub_cancel _ _
  have hf : (carry r p).first = before b := by
    change slide r p.first = _
    rw [hp.2.1,slide_before,hr]
  have hl : (carry r p).last = before (b+t) := by
    change slide r p.last = _
    rw [hp.2.2,carry_last,hr]
  refine ⟨carry r p,⟨?_,hf,hl⟩,rfl,carry_site r p p.last,carry_word r p,
    carry_reward r p,carry_duration r p⟩
  refine ⟨?_,?_,slide_le.mpr hp.1.2.2.1,carry_ordered r hp.1.2.2.2.1,
          carry_correct hr h hp,carry_complete hr h hp⟩
  · rw [hf]; exact .inl rfl
  · rw [hl]; exact .inl rfl

end TetrominoDeposition.Shells

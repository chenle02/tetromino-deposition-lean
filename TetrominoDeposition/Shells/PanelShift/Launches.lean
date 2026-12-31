/-
Le Chen. Transport a required ordinary launch in the half-open panel. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.PanelShift.Records

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.PanelShift

open Cell (AxisZ)
open Diameter (panel)

variable {X Y : AxisZ} {a b t r : ℝ} {x y : Layer} {i : ℤ} {z : Option Cell.Tag}

lemma required_launch (h : Required X none i x y z) :
    ∃ u e, Launch X u (i,e) ∧ x = before u ∧ y = after u ∧ z = some (i,e) := by
  rcases h with h | ⟨_,h,_⟩ | ⟨_,h,_⟩
  · exact h
  · contradiction
  · contradiction

lemma carry_required (hr : a+r = b)
    (h : ∀ s ∈ Ico 0 t, ∀ z, Launch X (a+s) z ↔ Launch Y (b+s) z)
    (hx : before a ≤ x) (hy : y ≤ before (a+t)) (hd : Required X none i x y z) :
    Required Y none i (slide r x) (slide r y) z := by
  obtain ⟨u,e,hu,rfl,rfl,rfl⟩ := required_launch hd
  refine .inl ⟨u+r,e,?_,rfl,rfl,rfl⟩
  have he := h (u-a) (window hx hy) (i,e)
  rw [add_sub_cancel,← hr,add_comm a r,add_assoc,add_sub_cancel,add_comm r u] at he
  exact he.mp hu

lemma carry_last (r a t : ℝ) :
    slide r (before (a+t)) = before (a+r+t) := by
  rw [slide_before,add_right_comm a t r]

lemma lower_pull {p : History} (hx : (carry r p).first ≤ x) :
    p.first ≤ slide (-r) x := by
  apply (slide_le (r := r)).mp
  rw [slide_undo]
  exact hx

lemma upper_pull {p : History} (hy : y ≤ (carry r p).last) :
    slide (-r) y ≤ p.last := by
  apply (slide_le (r := r)).mp
  rw [slide_undo]
  exact hy

end TetrominoDeposition.Shells.PanelShift

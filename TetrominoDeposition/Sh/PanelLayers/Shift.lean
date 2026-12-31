/-
Le Chen. Square IV.3 and V.3. Translate jointly priced paths to centre zero. Book, Chapter 20.
Adapted from Shells.Interior.SpatialPrices and Sh.AnchorValues for the square step count.
-/
module

public import TetrominoDeposition.Sh.AnchorPanelTarget
public import TetrominoDeposition.Shells.Interior.SpatialPrices

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.PanelLayers

open Graphical Shells
open Shells.Interior (shiftAxis shiftPath shift_across shift_finish shiftEnds
  shift_ends_undo shift_distance)

variable {n : Counts}

/-- All tags are true, so translating the count record already translates its axis. -/
lemma axis_shift (y : ℤ) (n : Counts) : Anchor.axis (shift y n) = shiftAxis y (Anchor.axis n) :=
  rfl

section Prices

variable {m : ℕ} {a T b x : ℝ} {ends : Fin m → ℤ × ℤ} {r : Fin m → ℝ} {p : History}

lemma shift_priced (y : ℤ) (hp : AnchorPanel.Priced n a T ends r p x) :
    AnchorPanel.Priced (shift y n) a T (shiftEnds y ends) r (shiftPath y p) x := by
  obtain ⟨hp,i,he,rfl⟩ := hp
  refine ⟨?_,i,?_,by simp [Anchor.pay,shiftPath]⟩
  · unfold Anchor.path
    rw [axis_shift]
    exact (shift_across y).mpr hp
  · rw [shiftEnds,← he,shift_finish]
    rfl

/-- Translating back gives a competitor at the original price, so the attained
maximum is unchanged even when the same pair has several list entries. -/
lemma shift_near (y : ℤ) (hp : AnchorPanel.Near n a T ends r b p) :
    AnchorPanel.Near (shift y n) a T (shiftEnds y ends) r b (shiftPath y p) := by
  obtain ⟨x,M,hp,hM,hb⟩ := hp
  obtain ⟨q,hq⟩ := hM.1
  refine ⟨x,M,shift_priced y hp,⟨⟨_,shift_priced y hq⟩,?_⟩,hb⟩
  rintro v ⟨u,hu⟩
  have h := shift_priced (-y) hu
  have he : shift (-y) (shift y n) = n := by
    funext i
    simp [shift]
  rw [he,shift_ends_undo] at h
  exact hM.2 ⟨_,h⟩

end Prices

/-- Shifting clocks by y subtracts y from both endpoints and from both
occupied sites on the witnessing layer. -/
lemma shift_wide (_hn : good n) {m : ℕ} {a T b w : ℝ} {ends : Fin m → ℤ × ℤ}
    {r : Fin m → ℝ} (y : ℤ) :
    AnchorPanel.Wide n a T b w ends r →
      AnchorPanel.Wide (shift y n) a T b w (fun i => ((ends i).1-y,(ends i).2-y)) r := by
  rintro ⟨p,q,c,hp,hq,hu,hv,hw⟩
  exact ⟨shiftPath y p,shiftPath y q,c,shift_near y hp,shift_near y hq,hu,hv,
    by rwa [shift_distance]⟩

end TetrominoDeposition.Sh.PanelLayers

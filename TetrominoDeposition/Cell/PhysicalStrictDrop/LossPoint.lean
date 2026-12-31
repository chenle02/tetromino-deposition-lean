/-
Le Chen. Four bounds on the attained maximum at a fixed centre. Book, Chapter 16
(E:tt-change-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.LossPrice

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell.PhysicalStrictDrop

open Graphical

/-- The cut at w suffices for the estimates with large displacement prices.
Confinement and the excess test are needed on just the last high-score class. -/
lemma loss_cover {n : Counts} {m : Marks} {w t : Time}
    {ζ v b z p l e K L Y H H₂ H₄ X : ℝ} {A : Prop}
    (hb : 0 < b) (hζ : 0 < ζ) (hz : ζ < 1/8) (hl : 0 < l) (hp : l < p) (he : 0 < e)
    (hx : X ∈ values n m w t v b ζ p l z)
    (hconf : ¬ A → ∀ (x y q : ℤ) (cs : List ℤ),
        Route n m w y (Ioc w (w+t)) cs x q →
        |(y:ℝ) - z| ≤ ζ * b^2 →
        -L ≤ ((q:ℝ) - (t:ℝ)*v)/b →
        1-ζ/4 ≤ ((x:ℝ)-y)/b^2 →
        inPhysicalStrip n m w t z b ζ cs x y q ∧ ((x:ℝ)-y)/b^2 ≤ 1+e)
    (hy : IsGreatest (physicalStripValues n m w t z v b ζ K) Y)
    (hf : ∀ x y q : ℤ, q ∈ weightsAt n m w (w+t) x y →
      |(y:ℝ) - z| ≤ b^2 → ((q:ℝ)-(t:ℝ)*v)/b ≤ H)
    (hu : ∀ u : ℝ, u ∈ modObjSet n m w t v b (2*(p+l)) z → u ≤ H₂)
    (ha : ∀ u : ℝ, u ∈ modObjSet n m w t v b (p+l) z → u ≤ H₄) :
    X ≤ H - (p-l) * (ζ/4) ∨ X ≤ H₂/2 - L/2 ∨
      X ≤ Y + (p+l)*e ∨ A ∧ X ≤ H₄ := by
  obtain ⟨x,y,q,⟨cs,hr⟩,hwin,rfl⟩ := hx
  have hwide := hwin.trans (mul_le_of_le_one_left (sq_nonneg b)
    (show ζ ≤ 1 by linarith only [hz]))
  let d := ((x:ℝ)-y)/b^2
  unfold objective
  by_cases hlow : d < 1-ζ/4
  · left
    have h := price_below hp hlow hζ
    unfold d at h
    linarith only [h,hf x y q ⟨cs,hr⟩ hwide]
  right
  have h := price_range hl hp d
  unfold d at h
  by_cases hbad : ((q:ℝ) - (t:ℝ)*v)/b < -L
  · left
    linarith only [h,hbad,hu _ (input_objective hb hr hwide)]
  right
  by_cases hA : A
  · exact .inr ⟨hA,by linarith only [h,ha _ (input_objective hb hr hwide)]⟩
  left
  obtain ⟨hs,hd⟩ := hconf hA x y q cs hr hwin (not_lt.mp hbad) (not_lt.mp hlow)
  have huY : ((q:ℝ) - (t:ℝ)*v)/b ≤ Y :=
    hy.2 (Or.inr ⟨x,y,q,cs,hr,hs,rfl⟩)
  have hpe := price_above hl hp he.le (show d - 1 ≤ e by unfold d; linarith only [hd])
  unfold d at hpe
  linarith only [huY,hpe]

end TetrominoDeposition.Cell.PhysicalStrictDrop

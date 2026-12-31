/-
Le Chen. Absorb the free list radius in a fixed polynomial allowance. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.PowerRatios

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

open Variables (Scales)

lemma specialize_fit {S : Scales} {v : ℝ → ℝ} (h : S.Physical v) {T P K κ : ℝ}
    (hκ : 0 < κ) (hT : S.t₀ ≤ T) (hw : 1/S.W S.t₀ ≤ T^κ)
    {n : ℕ} {l : Layout n} (hl : l.fits (T^P) (K*S.W T)) :
    l.fits ((T^κ)^(P/κ+1)*S.W T) (K*S.W T) := by
  cases l with
  | pairs ends => exact hl
  | free site =>
    have h₀ := zero_lt_one.trans_le h.t₀_ge
    have hp := h₀.trans_le hT
    have ha : 1 ≤ T^κ*S.W T :=
      ((div_le_iff₀ (power_width_pos h h₀)).mp hw).trans
        (mul_le_mul_of_nonneg_left (power_width_mono h h₀ hT) (Real.rpow_nonneg hp.le _))
    intro i
    refine (hl i).trans ?_
    rw [← Real.rpow_mul hp.le,mul_add,mul_div_cancel₀ _ hκ.ne',mul_one,
      Real.rpow_add hp,mul_assoc]
    exact le_mul_of_one_le_right (Real.rpow_nonneg hp.le _) ha

end TetrominoDeposition.Shells.Diameter

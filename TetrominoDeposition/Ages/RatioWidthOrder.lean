/-
Le Chen. Compare widths and cutoffs in either order of the two levels. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.WidthOrder

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {a γ M cap T t D E L : ℝ}

/-- The width ratio lies between the allowance ratio and the time ratio.
Reversing the two times also covers the case where both cutoffs hit the cap. -/
lemma ratio_width_between (hv : X.SpeedInput a γ M) (hc : 0 < cap) (u : ℝ)
    (hT : 0 < T) (ht : 0 < t) (hD : 0 < D) (hE : 0 < E) :
    let W := (D/X.cutoff u cap T D)/(E/X.cutoff u cap t E)
    min (D/E) (T/t) ≤ W ∧ W ≤ max (D/E) (T/t) := by
  intro W
  rcases le_total (D/E) (T/t) with h | h
  · rw [min_eq_left h,max_eq_right h]
    exact width_order hv hc u hT ht hD hE h
  rw [min_eq_right h,max_eq_left h]
  have h' := (inv_le_inv₀ (div_pos hD hE) (div_pos hT ht)).mpr h
  rw [inv_div,inv_div] at h'
  obtain ⟨hl,hu⟩ := width_order hv hc u ht hT hE hD h'
  have hW := div_pos (div_pos hE (cutoff_pos hv hc ht hE u))
    (div_pos hD (cutoff_pos hv hc hT hD u))
  constructor
  · simpa only [inv_div] using (inv_le_inv₀ (div_pos ht hT) hW).mpr hu
  simpa only [inv_div] using (inv_le_inv₀ hW (div_pos hE hD)).mpr hl

lemma ratio_width_cutoffs (hv : X.SpeedInput a γ M) (hc : 0 < cap) (u : ℝ)
    (hT : 0 < T) (ht : 0 < t) (hD : 0 < D) (hE : 0 < E)
    (hL : 1 ≤ L) (hu : D/E ≤ L*(T/t)) :
    let x := X.cutoff u cap T D
    let y := X.cutoff u cap t E
    let W := (D/x)/(E/y)
    min (D/E) (T/t) ≤ W ∧ W ≤ L*(T/t) ∧ x ≤ L*y ∧ (D/E ≤ T/t → x ≤ y) := by
  intro x y W
  obtain ⟨hl,hw⟩ := ratio_width_between hv hc u hT ht hD hE
  have hx : 0 < x := cutoff_pos hv hc hT hD u
  have hy : 0 < y := cutoff_pos hv hc ht hE u
  have hW : 0 < W := div_pos (div_pos hD hx) (div_pos hE hy)
  have he : W*(x/y) = D/E := by
    unfold W
    rw [div_div_div_comm,div_mul_cancel₀ _ (div_pos hx hy).ne']
  refine ⟨hl,hw.trans (max_le hu (le_mul_of_one_le_left (div_pos hT ht).le hL)),?_,?_⟩
  · rw [← div_le_iff₀ hy,← mul_le_mul_iff_right₀ hW,he,mul_comm W]
    have hL₀ := zero_le_one.trans hL
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hL₀)
    rw [mul_min_of_nonneg _ _ hL₀]
    exact le_min (le_mul_of_one_le_left (div_pos hD hE).le hL) hu
  intro h
  rw [← div_le_one hy,← mul_le_mul_iff_right₀ hW,he,mul_one]
  rw [min_eq_left h] at hl
  exact hl

end TetrominoDeposition.Ages.Diagram

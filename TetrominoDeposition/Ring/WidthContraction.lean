/-
Le Chen. Width under a common product of launches. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.Extremes
public import TetrominoDeposition.Ring.SpreadAlgebra
public import TetrominoDeposition.Ring.ResetTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L]

lemma widthSq_relative (h : Surface L) : widthSq (relative h) = widthSq h := by
  have hl : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hm : mean (relative h) = mean h - h 0 := by
    simp only [mean, relative, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hl]
  unfold widthSq
  rw [hm]
  simp only [relative, sub_sub_sub_cancel_right]

lemma halfRange_relative (h : Surface L) : halfRange (relative h) = halfRange h := by
  have hp : peak (relative h) = peak h - h 0 := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty (relative h)
      fun x _ => sub_le_sub (le_peak h x) le_rfl) ?_
    obtain ⟨x, hx⟩ := peak_attained h
    rw [hx]
    exact le_peak (relative h) x
  have hl : low (relative h) = low h - h 0 := by
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty (relative h)
      fun x _ => sub_le_sub (low_le h x) le_rfl)
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h
    change low h = h x at hx
    rw [hx]
    exact low_le (relative h) x
  unfold halfRange
  rw [hp, hl, sub_sub_sub_cancel_right]

/-- The reverse triangle inequality for finite vectors, by Cauchy–Schwarz. -/
private lemma sqrt_sum_reverse (u v : Surface L) :
    |Real.sqrt (∑ x, u x ^ 2) - Real.sqrt (∑ x, v x ^ 2)| ≤
      Real.sqrt (∑ x, (u x - v x)^2) := by
  have hu : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ x, v x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : (∑ x, (u x - v x)^2) =
      (∑ x, u x ^ 2) - 2 * (∑ x, u x * v x) + ∑ x, v x ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
      Finset.mul_sum]
  apply Real.abs_le_sqrt
  rw [sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv, he]
  linarith only [Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u v]

lemma width_reverse_triangle (f g : Surface L) :
    |Real.sqrt (widthSq f) - Real.sqrt (widthSq g)| ≤ Real.sqrt (widthSq (f-g)) := by
  have hm : mean (f-g) = mean f - mean g := by
    simp only [mean, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]
  have hs (x : ZMod L) : (f-g) x - mean (f-g) = (f x - mean f) - (g x - mean g) := by
    rw [Pi.sub_apply, hm, sub_sub_sub_comm]
  have hl : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  simp only [widthSq, hs, Real.sqrt_div' _ hl]
  rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg (L : ℝ))]
  exact div_le_div_of_nonneg_right
    (sqrt_sum_reverse (fun x => f x - mean f) (fun x => g x - mean g)) (Real.sqrt_nonneg _)

/-- The two extreme column differences enclose every output difference. -/
lemma halfRange_contraction {w : List (Letter L)} (hw : Fits w) (f g : Surface L) :
    halfRange (run w f - run w g) ≤ halfRange (f-g) := by
  have hu (x) : f x ≤ g x + peak (f-g) :=
    sub_le_iff_le_add'.mp (show f x - g x ≤ peak (f-g) from le_peak (f-g) x)
  have hl (x) : g x ≤ f x + -low (f-g) := by
    rw [← sub_eq_add_neg]
    exact le_sub_comm.mp (show low (f-g) ≤ f x - g x from low_le (f-g) x)
  have hp : peak (run w f - run w g) ≤ peak (f-g) :=
    Finset.sup'_le Finset.univ_nonempty (run w f - run w g) fun x _ =>
      sub_le_iff_le_add'.mpr (run_compare hw f g _ hu x)
  have hb : low (f-g) ≤ low (run w f - run w g) := by
    refine Finset.le_inf' Finset.univ_nonempty (run w f - run w g) fun x _ => ?_
    change low (f-g) ≤ run w f x - run w g x
    rw [le_sub_comm, sub_eq_add_neg]
    exact run_compare hw g f _ hl x
  exact div_le_div_of_nonneg_right (sub_le_sub hp hb) (by norm_num : (0 : ℝ) ≤ 2)

theorem width_contraction {w : List (Letter L)} (hw : Fits w) (f g : Surface L) :
    |Real.sqrt (widthSq (run w f)) - Real.sqrt (widthSq (run w g))| ≤ halfRange (f-g) := by
  calc
    _ ≤ Real.sqrt (widthSq (run w f - run w g)) := width_reverse_triangle _ _
    _ ≤ halfRange (run w f - run w g) :=
      (Real.sqrt_le_left (halfRange_nonneg _)).mpr (width_le_halfRange _)
    _ ≤ _ := halfRange_contraction hw f g

end TetrominoDeposition.Ring

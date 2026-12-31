/-
Le Chen. The common slope and its speed gain at the long age. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.ScaleSmall

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell.PhysicalExcess

open Shells.Variables

private lemma scale_long {b d r t p : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hr : 0 < r) (ht : 0 < t) (hrt : 2*p^2*r ≤ t)
    (h : b^2 / r ≤ 2 * (d^2 / t)) : p ≤ (1 / b)*d := by
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hb]
  apply le_of_sq_le_sq _ hd.le
  apply le_of_mul_le_mul_left _ (show 0 < 2*r by positivity)
  rw [← mul_div_assoc, div_le_div_iff₀ hr ht] at h
  rw [mul_pow]
  linarith only [h, mul_le_mul_of_nonneg_right hrt (sq_nonneg b)]

private lemma scale_displacement {a b d j n : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hj : 0 < j) (hn : 0 < n) (hl : b ≤ n*a) (hf : j*a^2 ≤ 2*d^2) :
    (1/(2*n))*j ≤ (1/b)*d^2/a := by
  rw [one_div, inv_mul_eq_div, one_div, inv_mul_eq_div, div_div,
    div_le_div_iff₀ (by positivity) (mul_pos hb ha)]
  linarith only [mul_le_mul_of_nonneg_left hl (mul_pos hj ha).le,
    mul_le_mul_of_nonneg_left hf hn.le]

lemma slope_bounds {v B : ℝ → ℝ} {s r n t j p η : ℝ} (hB : PhysicalScaleProps v B)
    (hs : 0 < s) (hn : 1 ≤ n) (hr : r = n*s) (hp : 1 ≤ p) (ht : t = j*s)
    (hrt : 2*p^2*r ≤ t) (hflat : B s ^ 2 / s ≤ (1+η)*(B t ^ 2 / t)) (he : η ≤ 1) :
    let h := 1 / B r
    0 < kappa v h ∧ p ≤ h*B t ∧ (1/(2*n))*j ≤ h*(B t)^2/B s ∧
      h*B t^2 ≤ t*kappa v h ∧ t*kappa v h ≤ (1+η)*(h*B t^2) := by
  have hsr : s ≤ r := hr.symm ▸ le_mul_of_one_le_left hs.le hn
  have hr0 := hs.trans_le hsr
  have hrt' : r ≤ t := (le_mul_of_one_le_left hr0.le
    (show 1 ≤ 2*p^2 by nlinarith only [hp])).trans hrt
  have ht0 := hr0.trans_le hrt'
  have hj : 0 < j := pos_of_mul_pos_left (ht ▸ ht0) hs.le
  have hBr := hB.1 r hr0
  have hu := PhysicalScaleDrop.u_antitone_of_sqrt_ratio hB.1 hB.2.2.2.2.2
  have hrs := hu s r hs hsr
  have htr := hu r t hr0 hrt'
  have h2 := hflat.trans (mul_le_mul_of_nonneg_right
    (show 1+η ≤ 2 by linarith only [he]) (div_nonneg (sq_nonneg _) ht0.le))
  have hk : kappa v (1 / B r) = B r / r := by
    rw [eq_div_iff hr0.ne', mul_comm]
    exact hB.2.2.2.2.1 r hr0
  refine ⟨hk.symm ▸ div_pos hBr hr0,
    scale_long hBr (hB.1 t ht0) hr0 ht0 hrt (hrs.trans h2),
    scale_displacement (hB.1 s hs) hBr hj (zero_lt_one.trans_le hn)
      (scale_linear hB hs hn hr) (scale_square hs ht0 ht h2), ?_, ?_⟩
  · rw [hk, one_div, inv_mul_eq_div, ← mul_div_assoc, div_le_div_iff₀ hBr hr0]
    rw [div_le_div_iff₀ ht0 hr0] at htr
    linarith only [htr]
  · rw [hk, one_div, inv_mul_eq_div, ← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff₀ hr0 hBr]
    have h := hrs.trans hflat
    rw [← mul_div_assoc, div_le_div_iff₀ hr0 ht0] at h
    linarith only [h]

end TetrominoDeposition.Cell.PhysicalExcess

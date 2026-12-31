/-
Le Chen. Continuity of the line scale on the closed time ray. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalMatch.Target

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Matching

variable {B : ℝ → ℝ} {t₀ a R : ℝ}

/-- For s ≤ t the square-root ratio is at most the time ratio. -/
lemma slope_le (hr : Box.firstRatios B t₀ a R) {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) :
    B t / t ≤ B s / s := by
  have hs₀ : 0 < s := zero_lt_one.trans_le (hr.1.trans hs)
  have h := (hr.2.2.2.2.2 s t hs hst).2.trans
    (Real.sqrt_le_self_iff.mpr (.inr ((one_le_div₀ hs₀).mpr hst)))
  rw [div_le_div_iff₀ (hr.2.2.2.1 s hs) hs₀, mul_comm t] at h
  exact (div_le_div_iff₀ (hs₀.trans_le hst) hs₀).mpr h

/-- The increment from y to x ≥ y is at most (x-y) B(y)/y.
The resulting uniform bound also covers the initial endpoint. -/
lemma continuous_scale (hr : Box.firstRatios B t₀ a R) : ContinuousOn B (Ici t₀) := by
  have ht : 0 < t₀ := zero_lt_one.trans_le hr.1
  apply LipschitzOnWith.continuousOn
    (K := (B t₀ / t₀).toNNReal)
  apply LipschitzOnWith.of_le_add_mul'
  intro x hx y hy
  rcases le_total x y with h | h
  · exact (hr.2.2.2.2.1 hx hy h).trans (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg (hr.2.2.2.1 _ le_rfl).le ht.le) dist_nonneg))
  · have hy₀ : 0 < y := ht.trans_le hy
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    calc
      B x ≤ B y / y * x := (div_le_iff₀ (hy₀.trans_le h)).mp (slope_le hr hy h)
      _ = B y + B y / y * (x - y) := by
        rw [mul_sub, div_mul_cancel₀ _ hy₀.ne']
        ring
      _ ≤ B y + B t₀ / t₀ * (x - y) := by
        exact add_le_add_right (mul_le_mul_of_nonneg_right (slope_le hr le_rfl hy)
          (sub_nonneg.mpr h)) _

end TetrominoDeposition.Ring.Matching

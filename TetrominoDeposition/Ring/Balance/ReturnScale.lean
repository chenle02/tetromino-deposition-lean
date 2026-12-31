/-
Le Chen. Return cost and radius at the length of the middle interval. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Balance.Target

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace TetrominoDeposition.Ring.Balance

/-- Apply the two upper ratio bounds at r/h = m. -/
lemma return_scale {B : ℝ → ℝ} {t₀ a b R m h L ρ : ℝ}
    (hf : Box.firstRatios B t₀ a R)
    (hb : ∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b)
    (hh : t₀ ≤ h) (hm : 1 ≤ m) (hL : L / (B h)^2 = ρ^2) :
    B (m*h) / (m*B h) ≤ R * m^(b-1) ∧
    (B (m*h))^2 / L ≤ R^2 * m^(2*b) / ρ^2 ∧
    (B (m*h))^2 ≤ m*(B h)^2 ∧ B (m*h) ≤ Real.sqrt m * B h := by
  have hp : 0 < h := zero_lt_one.trans_le (hf.1.trans hh)
  have hw := hf.2.2.2.1 h hh
  have ht := le_mul_of_one_le_left hp.le hm
  have hy := hf.2.2.2.1 _ (hh.trans ht)
  have hm' : 0 < m := zero_lt_one.trans_le hm
  have he : m*h/h = m := by field_simp
  have hu := (hf.2.2.2.2.2 h _ hh ht).2
  have hv := hb h _ hh ht
  rw [he] at hu hv
  have hw' := (div_le_iff₀ hw).mp hu
  refine ⟨?_, ?_, ?_, hw'⟩
  · rw [mul_comm m (B h), ← div_div, Real.rpow_sub_one hm'.ne', ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hv hm'.le
  · have hsq := pow_le_pow_left₀ (by positivity) hv 2
    rw [div_pow, mul_pow, ← Real.rpow_two (m^b), ← Real.rpow_mul hm'.le, mul_comm b] at hsq
    have hh' := div_le_div_of_nonneg_right hsq (sq_nonneg ρ)
    rw [← hL, div_div_div_cancel_right₀ (by positivity : (B h)^2 ≠ 0), hL] at hh'
    exact hh'
  · have hsq := pow_le_pow_left₀ hy.le hw' 2
    rwa [mul_pow, Real.sq_sqrt hm'.le] at hsq

lemma return_cost {ρ m w y U δ : ℝ} (hw : 0 < w) (hm : 0 < m)
    (hU : 0 < U) (hδ : 0 < δ) (hl : ρ ≤ m)
    (hx : 2*U/δ < Real.sqrt ρ) (hy : y ≤ Real.sqrt m * w) :
    U*y < δ*m*w/2 := by
  have hu : U < δ * Real.sqrt m / 2 := by
    linarith only [(div_lt_iff₀ hδ).mp (hx.trans_le (Real.sqrt_le_sqrt hl))]
  calc
    _ ≤ U * (Real.sqrt m * w) := mul_le_mul_of_nonneg_left hy hU.le
    _ < δ * Real.sqrt m / 2 * (Real.sqrt m * w) :=
      mul_lt_mul_of_pos_right hu (by positivity)
    _ = δ * (Real.sqrt m)^2 * w / 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hm.le]

end TetrominoDeposition.Ring.Balance

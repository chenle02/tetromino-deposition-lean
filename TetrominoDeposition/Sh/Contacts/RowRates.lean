/-
Le Chen. T:sh-order. Scalar allowances for segment tests and connections. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Lengths

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

namespace RowRates
variable {h l b d K L w om y : ℝ}

lemma rescale (hb : 0 < b) (hd : 0 < d) (hK : d^L ≤ K)
    (hw : 1 ≤ w) (hh : 1 ≤ h) (hr : K * w * h^(1/2:ℝ) ≤ b^L * l) :
    w * h^(1/2:ℝ) ≤ (b/d)^L * l := by
  rw [Real.div_rpow hb.le hd.le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_trans _ hr
  calc
    _ = d^L * w * h^(1/2:ℝ) := by ring
    _ ≤ _ := by gcongr

lemma segment (hh : 1 ≤ h) (hl : 1 ≤ l) (hl' : l ≤ h^3) (ho : 0 < om) (ho' : om < 1/4)
    (hy : 1 ≤ y) {a : ℝ} (ha' : h^(1/2:ℝ) ≤ a * l) :
    h^(1/4:ℝ) * y^(1-om/4) ≤ a * (y*l)^(1-om/4) := by
  have h0 : 0 < h := by linarith
  have l0 : 0 < l := by linarith
  have r : l^(om/4) ≤ h^(1/4:ℝ) := calc
    _ ≤ (h^3)^(om/4) := by gcongr
    _ ≤ h^(1/4:ℝ) := by
      rw [← Real.rpow_natCast_mul h0.le]
      exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num; linarith)
  have s : h^(1/4:ℝ) ≤ a * l^(1-om/4) := by
    rw [Real.rpow_sub l0, Real.rpow_one, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ ≤ h^(1/4:ℝ) * h^(1/4:ℝ) := by gcongr
      _ = h^(1/2:ℝ) := by rw [← Real.rpow_add h0]; norm_num
      _ ≤ _ := ha'
  rw [Real.mul_rpow (by linarith : 0 ≤ y) l0.le, mul_left_comm, ← mul_assoc]
  nlinarith only [mul_le_mul_of_nonneg_right s (Real.rpow_nonneg (by linarith : 0 ≤ y) (1-om/4))]

lemma connection (hh : 1 ≤ h) (hw : 1 ≤ w) (hb : 0 < b) (hd : 0 < d)
    {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (hK : C*d^L ≤ K) (hK' : c⁻¹*d^2 ≤ K)
    (hr : K * w * h^(1/2:ℝ) ≤ b^L * l)
    (hr' : K * w * h^(1/2:ℝ) ≤ b^(2:ℝ) * l) :
    C * (b/d)^(-L) ≤ l ∧ w ≤ c * (b/d)^2 * l ∧ h^(1/2:ℝ) ≤ (b/d)^L * l := by
  have h1 := Real.one_le_rpow hh (by norm_num : (0:ℝ) ≤ 1/2)
  have hk : d^L ≤ K := (le_mul_of_one_le_left (by positivity : 0 ≤ d^L) hC).trans hK
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hk
  have h2 := rescale hb hd hk hw hh hr
  refine ⟨?_,?_,(le_mul_of_one_le_left (by positivity) hw).trans h2⟩
  · rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_iff₀ (by positivity),
      Real.div_rpow hb.le hd.le, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ ≤ K := hK
      _ ≤ K*w*h^(1/2:ℝ) := le_trans (le_mul_of_one_le_right (by positivity) hw)
        (le_mul_of_one_le_right (by positivity) h1)
      _ ≤ _ := hr
      _ = _ := mul_comm _ _
  · rw [mul_assoc c, div_pow, div_mul_eq_mul_div, ← mul_div_assoc,
      le_div_iff₀ (by positivity), ← div_le_iff₀' hc, div_eq_inv_mul]
    rw [Real.rpow_two] at hr'
    calc
      _ = c⁻¹*d^2*w := by ring
      _ ≤ K*w := by gcongr
      _ ≤ K*w*h^(1/2:ℝ) := le_mul_of_one_le_right (by positivity) h1
      _ ≤ _ := hr'

end RowRates

end TetrominoDeposition.Sh.Contacts

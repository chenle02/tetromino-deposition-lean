/-
Le Chen. T:sh-order, I10i, P:sh-bar-count V.2 and V.4. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.Oscillation
public import TetrominoDeposition.Shells.Diameter.ControlScale
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Graphical Shells Shells.Variables

variable {S : Scales} {g : ℝ → ℝ} {q l : ℝ}

lemma allowance (hS : S.Physical g) (hs : SupportBounds S g) (hcone : cone g q l) :
    ∃ (δ C : ℝ) (m : ℕ), 0 < δ ∧ δ ≤ q ∧ 1 ≤ C ∧
      ∀ᶠ r : ℝ in atTop, ∀ d : ℝ, |d| ≤ δ*r →
        r * Dual.phi g (d/r) ≤ C * S.B r * (1+|d| / S.W r)^m := by
  obtain ⟨B,w,m,hB,hw,_,h⟩ := hs
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hcone.1 hw)
  have hB' := zero_lt_one.trans hB
  have he := (h q l hcone).2.2.2.2 (x/B)
  rw [mul_div_cancel₀ _ hB'.ne'] at he
  obtain ⟨c,C,_,_,hu⟩ := (he hx hx').2
  refine ⟨x/B,max C 1,m,div_pos hx hB',
    (div_le_self hx.le hB.le).trans (hx'.le.trans (min_le_left _ _)),le_max_right _ _,?_⟩
  filter_upwards [hu,eventually_gt_atTop 0] with r hr hr₀ d hd
  have hh := (hr d).2 hd
  have hz : 0 ≤ S.B r * (1+|d| / S.W r)^m := by
    have h₁ := hS.pos _ hr₀
    have h₂ : 0 ≤ S.W r := sq_nonneg _
    exact mul_nonneg h₁.le (pow_nonneg
      (add_nonneg zero_le_one (div_nonneg (abs_nonneg _) h₂)) _)
  rw [mul_assoc] at hh ⊢
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hz)

lemma noise {C D c T : ℝ} (hD : 0 < D) (ht : 1 ≤ T)
    (hC : C ≤ T) :
    D*T^(-c) + C*Real.exp (-(4*Real.log T)) ≤ (D+1)*T^(-min c 3) := by
  have h := Diameter.control_noise (A := 3) (zero_lt_one.trans_le ht) hC
  rw [show (3:ℝ)+1 = 4 by norm_num] at h
  rw [add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht
    (neg_le_neg (min_le_left _ _))) hD.le) (h.trans
      (Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg (min_le_right _ _))))

end TetrominoDeposition.Sh.Upright.Trace.Meet

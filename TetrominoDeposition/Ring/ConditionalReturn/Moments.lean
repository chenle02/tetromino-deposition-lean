/-
Le Chen. From a geometric sequence of reward tails to a uniform Lᵠ bound. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.MomentsSum
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Ring.Returns

universe u

private lemma moment_root {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {b C q : ℝ} (hx : Measurable X) (hb : 0 < b) (hC : 0 < C) (hq : 0 < q)
    (hi : (∫⁻ ω, ENNReal.ofReal (|X ω|^q) ∂P) ≤ ENNReal.ofReal (C * b^q)) :
    MemLp X (ENNReal.ofReal q) P ∧ lpNorm X (ENNReal.ofReal q) P ≤ C^(q⁻¹) * b := by
  have he := (ENNReal.ofReal_pos.mpr hq).ne'
  have ht : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have h : (∫⁻ ω, ‖X ω‖ₑ ^ (ENNReal.ofReal q).toReal ∂P) ≤ ENNReal.ofReal (C * b^q) := by
    simp_rw [ENNReal.toReal_ofReal hq.le, ← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
    exact hi
  refine ⟨(memLp_iff_lintegral_rpow_eNorm_lt_top he ht hx.aestronglyMeasurable).mpr
    (h.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal he ht hx.aestronglyMeasurable,
    ← ENNReal.toReal_rpow, one_div]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (show 0 ≤ C * b^q by positivity)] at hreal
  refine (Real.rpow_le_rpow ENNReal.toReal_nonneg hreal
    (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans_eq ?_
  rw [ENNReal.toReal_ofReal hq.le, Real.mul_rpow hC.le (by positivity),
    Real.rpow_rpow_inv hb.le hq.ne']

/-- Absorb the first J levels into the initial threshold. All constants
are chosen before the probability space and the physical scale b. -/
lemma dyadic_moment {q A r : ℝ} (hq : 1 ≤ q) (hA : 0 < A) (hr : q * Real.log 4 < r)
    (J : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X : Ω → ℝ) (b : ℝ), Measurable X → 0 < b →
      (∀ j : ℕ, J ≤ j → P.real {ω | b * 4^j < |X ω|} ≤ A * Real.exp (-(r*j))) →
      MemLp X (ENNReal.ofReal q) P ∧ lpNorm X (ENNReal.ofReal q) P ≤ K*b := by
  have hq' := zero_lt_one.trans_le hq
  have hr' : 0 < r := (mul_pos hq' (Real.log_pos (by norm_num : (1 : ℝ) < 4))).trans hr
  obtain ⟨C,hC,hbound⟩ := dyadic_integral.{u} hq' hA hr
  refine ⟨C^(q⁻¹) * 4^J, by positivity, ?_⟩
  intro Ω _ P _ X b hx hb ht
  have hscale : 0 < b * 4^J := by positivity
  have hi : (∫⁻ ω, ENNReal.ofReal (|X ω|^q) ∂P) ≤ ENNReal.ofReal (C * (b * 4^J)^q) := by
    apply hbound P X _ hx hscale
    intro n
    rw [mul_assoc, ← pow_add]
    refine (ht (J+n) (Nat.le_add_right _ _)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hr'.le))) hA.le)
    exact_mod_cast Nat.le_add_left n J
  have hm := moment_root hx hscale hC hq' hi
  exact ⟨hm.1, hm.2.trans_eq (by ring)⟩

end TetrominoDeposition.Ring.Returns

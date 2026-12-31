/-
Le Chen. The gain probability and the cost of an unsuitable site. Book, Chapter 20.
The first inequality also occurs in Mix.exponents_room, here deduced from exp x ≥ 1 + x.
-/
module

public import TetrominoDeposition.Cell.SlabTarget
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Contacts.SuccessRates

/-- One threshold, independent of the duration, lists and clock space. -/
def threshold (C lam : ℝ) : ℝ := max 100 ((4 * C) ^ (1 / lam))

lemma threshold_one (C lam : ℝ) : 1 ≤ threshold C lam :=
  (by norm_num : (1 : ℝ) ≤ 100).trans (le_max_left _ _)

/-- The local exclusion after a redraw can consume exp(−1.3z) of the gain. -/
lemma room {z : ℝ} (hz : 10 ≤ z) :
    Real.exp (-(1.2 * z)) + Real.exp (-(1.3 * z)) ≤ Real.exp (-(1.1 * z)) := by
  have he : 2 ≤ Real.exp (0.1 * z) := by linarith [Real.add_one_le_exp (0.1 * z)]
  have hu := mul_le_mul_of_nonneg_right he (Real.exp_nonneg (-(1.2 * z)))
  rw [← Real.exp_add, show 0.1 * z + -(1.2 * z) = -(1.1 * z) by ring] at hu
  have hd : Real.exp (-(1.3 * z)) ≤ Real.exp (-(1.2 * z)) := Real.exp_le_exp.mpr (by linarith)
  linarith only [hu, hd]

lemma gain {z : ℝ} (hz : 10 ≤ z) :
    Real.exp (-(1.2 * z)) ≤ Real.exp (-(1.1 * z)) - Real.exp (-(1.3 * z)) :=
  le_sub_iff_add_le.mpr (room hz)

/-- The power saving ensures 4z ≤ ℓ and the lower power gives z ≥ 10. -/
lemma sizes {h z ℓ C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam)
    (hh : threshold C lam ≤ h) (hlo : h^(1/2 : ℝ) ≤ z)
    (hhi : z ≤ C * h^(1-lam)) (hℓ : h ≤ ℓ) :
    100 ≤ h ∧ 10 ≤ z ∧ 4 * z ≤ ℓ := by
  obtain ⟨hh',hc⟩ := max_le_iff.mp hh
  have hp : 0 < h := by linarith only [hh']
  have hbase : 0 ≤ 4 * C := by positivity
  have hc' := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hc hlam.le
  rw [← Real.rpow_mul hbase, one_div, inv_mul_cancel₀ hlam.ne', Real.rpow_one] at hc'
  refine ⟨hh',?_,?_⟩
  · rw [← Real.sqrt_eq_rpow] at hlo
    have hs : Real.sqrt 100 = 10 := by
      rw [show (100 : ℝ) = 10^2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact hs.ge.trans ((Real.sqrt_le_sqrt hh').trans hlo)
  · calc
      4 * z ≤ 4 * (C * h^(1-lam)) := mul_le_mul_of_nonneg_left hhi (by norm_num)
      _ = 4 * C * h^(1-lam) := (mul_assoc _ _ _).symm
      _ ≤ h^lam * h^(1-lam) := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = h := by rw [← Real.rpow_add hp, show lam + (1-lam) = 1 by ring, Real.rpow_one]
      _ ≤ ℓ := hℓ

/-- The possible exits together cost at most one additional exclusion. -/
lemma exits {h z ℓ w : ℝ} (hh : 100 ≤ h) (hℓ : h ≤ ℓ)
    (hw : 2 * w + 1 ≤ 3 * h) (hz : 4 * z ≤ ℓ) :
    (2 * w + 1) * Real.exp (-ℓ) ≤ Real.exp (-(1.75 * z)) := by
  have hl := hh.trans hℓ
  have hq := Real.quadratic_le_exp_of_nonneg (x := ℓ/2) (by linarith)
  have he : 2 * w + 1 ≤ Real.exp (ℓ/2) := by
    nlinarith only [hw, hℓ, hq, hl, mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ ℓ by linarith)]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [hz,hl])

lemma failure {h z ℓ w : ℝ} (hh : 100 ≤ h) (hℓ : h ≤ ℓ)
    (hw : 2 * w + 1 ≤ 3 * h) (hz : 10 ≤ z) (hzℓ : 4 * z ≤ ℓ) :
    (2 * Real.exp (-(1.75 * z)) + (2 * w + 1) * Real.exp (-ℓ)) * Real.exp (1.3 * z) ≤
      Real.exp (-(1/4 * z)) := by
  have he : 3 ≤ Real.exp (0.2 * z) := by linarith [Real.add_one_le_exp (0.2 * z)]
  have hcost : 2 * Real.exp (-(1.75 * z)) + (2 * w + 1) * Real.exp (-ℓ) ≤
      3 * Real.exp (-(1.75 * z)) := by linarith only [exits hh hℓ hw hzℓ]
  refine (mul_le_mul_of_nonneg_right hcost (Real.exp_nonneg _)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Both estimates at the actual rate ℓ I(b), with the caller's association
of the products. -/
lemma of_lengths {I : ℝ → ℝ} {ρ lam A C h b : ℝ} {w ℓ : ℕ}
    (hl : Cell.Slab.Lengths I ρ lam A C h b w ℓ) (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hlam : 0 < lam) (hh : threshold C lam ≤ h) :
    Real.exp (-(1.2 * ℓ * I b)) + Real.exp (-(1.3 * ℓ * I b)) ≤
      Real.exp (-(1.1 * ℓ * I b)) ∧
    (2 * Real.exp (-(1.75 * ℓ * I b)) + (2 * (w : ℝ) + 1) * Real.exp (-(ℓ : ℝ))) *
      Real.exp (1.3 * ℓ * I b) ≤ Real.exp (-(1/4 * ℓ * I b)) := by
  obtain ⟨_, hb, _, _, hw, _, hlo, _, hmin, hmax⟩ := hl
  have hh₀ := zero_le_one.trans ((threshold_one C lam).trans hh)
  have hℓ : h ≤ (ℓ : ℝ) := (le_mul_of_one_le_left hh₀ hA).trans
    (hlo.trans (mul_le_of_le_one_left (by positivity) (by linarith only [hb])))
  obtain ⟨hh',hz,hzℓ⟩ := sizes hC hlam hh hmin hmax hℓ
  have hcard : 2 * (w : ℝ) + 1 ≤ 3 * h := by linarith only [hw,hh']
  simpa only [mul_assoc] using And.intro (room hz) (failure hh' hℓ hcard hz hzℓ)

end TetrominoDeposition.Sh.Contacts.SuccessRates

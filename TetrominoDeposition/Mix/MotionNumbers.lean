/-
Le Chen. Numbers for the tests of motion. A test of radius R at least h^E pays
for the loss of the tolerance. A test of smaller radius still fails rarely. Many independent
slabs pay for the whole region. No probability enters here.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace TetrominoDeposition.Mix

variable {h b γ D om R : ℝ}

/-- The loss of the tolerance b/10^12. -/
lemma loss_low (hh : 1 ≤ h) (hD : 0 < D) (hb : h ^ (-γ) ≤ b) :
    ((10:ℝ)^12) ^ (-D) * h ^ (-(γ*D)) ≤ (b / 10^12) ^ D := by
  have h0 : 0 < h := by linarith
  have e : h ^ (-(γ*D)) = (h ^ (-γ)) ^ D := by rw [← Real.rpow_mul h0.le]; congr 1; ring
  rw [e, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hD.le
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- Above the radius h^E the power om/2 pays for the loss. -/
lemma high_pays (hh : 1 ≤ h) (hD : 0 < D) (hb : h ^ (-γ) ≤ b) (h0 : 0 < om) {E : ℕ}
    (hE : γ * D ≤ E * (om/2)) (hR : h ^ E ≤ R) :
    ((10:ℝ)^12) ^ (-D) * R ^ (1 - om) ≤ (b / 10^12) ^ D * R ^ (1 - om/2) := by
  have p : 0 < h := by linarith
  have pR : 0 < R := (by positivity : 0 < h ^ E).trans_le hR
  have g1 : h ^ (γ*D) ≤ R ^ (om/2) := by
    calc h ^ (γ*D) ≤ h ^ ((E:ℝ) * (om/2)) := Real.rpow_le_rpow_of_exponent_le hh hE
      _ = (h ^ E) ^ (om/2) := by rw [Real.rpow_mul p.le, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hR (by linarith)
  have g2 : 1 ≤ h ^ (-(γ*D)) * R ^ (om/2) := by
    rw [Real.rpow_neg p.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
    exact g1
  have e : R ^ (1 - om/2) = R ^ (om/2) * R ^ (1 - om) := by
    rw [← Real.rpow_add pR]; congr 1; ring
  rw [e, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc ((10:ℝ)^12) ^ (-D) ≤ ((10:ℝ)^12) ^ (-D) * (h ^ (-(γ*D)) * R ^ (om/2)) :=
        le_mul_of_one_le_right (by positivity) g2
    _ = (((10:ℝ)^12) ^ (-D) * h ^ (-(γ*D))) * R ^ (om/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (loss_low hh hD hb) (by positivity)

/-- At every radius from h on, the tests fail with a chance exponentially small in h^(1/4). -/
lemma low_rare (hh : 1 ≤ h) (hD : 0 < D) (hb : h ^ (-γ) ≤ b) (h1 : om ≤ 1)
    (hγ : γ * D ≤ 1/4) (hR : h ≤ R) :
    ((10:ℝ)^12) ^ (-D) * h ^ (1/4 : ℝ) ≤ (b / 10^12) ^ D * R ^ (1 - om/2) := by
  have p : 0 < h := by linarith
  have g1 : h ^ (1/2 : ℝ) ≤ R ^ (1 - om/2) :=
    (Real.rpow_le_rpow_of_exponent_le hh (by linarith)).trans
      (Real.rpow_le_rpow p.le hR (by linarith))
  have g2 : h ^ (1/4 : ℝ) ≤ h ^ (-(γ*D)) * h ^ (1/2 : ℝ) := by
    rw [← Real.rpow_add p]
    exact Real.rpow_le_rpow_of_exponent_le hh (by linarith)
  calc _ ≤ ((10:ℝ)^12) ^ (-D) * (h ^ (-(γ*D)) * h ^ (1/2 : ℝ)) :=
        mul_le_mul_of_nonneg_left g2 (by positivity)
    _ = (((10:ℝ)^12) ^ (-D) * h ^ (-(γ*D))) * h ^ (1/2 : ℝ) := by ring
    _ ≤ _ := mul_le_mul (loss_low hh hD hb) g1 (by positivity)
        (Real.rpow_nonneg (div_nonneg ((by positivity : 0 ≤ h ^ (-γ)).trans hb) (by norm_num)) _)

/-- A power of h is small against an exponential. -/
lemma power_small (K : ℝ) (n : ℕ) {c s ε : ℝ} (hc : 0 < c) (hs : 0 < s) (hε : 0 < ε) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ h : ℝ, H ≤ h → K * h ^ n * Real.exp (-(c * h ^ s)) ≤ ε := by
  have t : Tendsto (fun h : ℝ => K * (h ^ n * Real.exp (-(c * h ^ s)))) atTop (𝓝 (K * 0)) := by
    refine Tendsto.const_mul K ?_
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n/s) c hc).comp
      (tendsto_rpow_atTop hs)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with h hh
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul hh.le, mul_div_cancel₀ _ hs.ne', Real.rpow_natCast, neg_mul]
  rw [mul_zero] at t
  obtain ⟨H,hH⟩ := eventually_atTop.1 (t.eventually_lt_const hε)
  refine ⟨max H 1,le_max_right _ _,fun h hh => ?_⟩
  rw [mul_assoc]
  exact (hH h ((le_max_left _ _).trans hh)).le

/-- The number of independent slabs pays for the region of radius Dl. -/
lemma blocks_pay (hh : 1 ≤ h) (h0 : 0 < om) (h1 : om < 1) {V Cd Dl : ℝ} (hV : 1 ≤ V) (hCd : 1 ≤ Cd)
    {E P N q : ℕ} (hEP : E ≤ P) (hP : (E:ℝ) + 2 ≤ P * om) (hDl0 : 0 ≤ Dl)
    (hDl : Dl ≤ Cd * h ^ (P+2)) (hN : h ^ P ≤ N) (hq0 : 0 < q) (hq : (q:ℝ) ≤ V * h ^ E + 2) :
    Real.exp (-1) ^ (N / q) ≤ Real.exp 1 * Real.exp (-(1 / ((V+2) * Cd) * Dl ^ (1 - om))) := by
  have p : 0 < h := by linarith
  have g1 : Dl ^ (1 - om) ≤ Cd * h ^ (P - E) := by
    calc Dl ^ (1 - om) ≤ (Cd * h ^ (P+2)) ^ (1 - om) := Real.rpow_le_rpow hDl0 hDl (by linarith)
      _ = Cd ^ (1 - om) * (h ^ (P+2)) ^ (1 - om) := Real.mul_rpow (by linarith) (by positivity)
      _ ≤ Cd * h ^ (P - E) := by
        refine mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hCd (by linarith)).trans_eq
          (Real.rpow_one Cd)) ?_ (by positivity) (by linarith)
        rw [← Real.rpow_natCast h (P+2), ← Real.rpow_mul p.le, ← Real.rpow_natCast h (P - E)]
        refine Real.rpow_le_rpow_of_exponent_le hh ?_
        rw [Nat.cast_sub hEP]
        push_cast
        nlinarith
  have q0 : (0:ℝ) < q := by exact_mod_cast hq0
  have g2 : (N:ℝ) / q ≤ (N / q : ℕ) + 1 := by
    rw [div_le_iff₀ q0]
    have k := (Nat.lt_mul_div_succ N hq0).le
    rw [mul_comm] at k
    exact_mod_cast k
  have g3 : h ^ (P - E) / (V+2) ≤ (N:ℝ) / q := by
    rw [div_le_div_iff₀ (by linarith) q0]
    have e : h ^ P = h ^ (P - E) * h ^ E := by rw [← pow_add]; congr 1; omega
    have k1 : (q:ℝ) ≤ (V+2) * h ^ E := by
      have : 1 ≤ h ^ E := one_le_pow₀ hh
      nlinarith
    calc h ^ (P - E) * q ≤ h ^ (P - E) * ((V+2) * h ^ E) :=
          mul_le_mul_of_nonneg_left k1 (by positivity)
      _ = h ^ P * (V+2) := by rw [e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hN (by linarith)
  have g4 : 1 / ((V+2) * Cd) * Dl ^ (1 - om) ≤ h ^ (P - E) / (V+2) := by
    rw [one_div, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) (by linarith)]
    calc Dl ^ (1 - om) * (V+2) ≤ (Cd * h ^ (P - E)) * (V+2) :=
          mul_le_mul_of_nonneg_right g1 (by linarith)
      _ = _ := by ring
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

end TetrominoDeposition.Mix

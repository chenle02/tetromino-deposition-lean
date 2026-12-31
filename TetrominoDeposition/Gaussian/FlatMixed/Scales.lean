/-
Le Chen. Scale and horizon schedule for G02. With `W s = (B s)^2` and physical ratios `0 < a <
b < 1/2`, choose `θ` between `1/(2b)` and `1/(2a)` and the integer schedule `n m = ⌈m^θ⌉₊`.
For large `m` we get `m ≤ W (n m)`, `2m ≤ n m`, `t₀ ≤ n m`, and at the common horizon `N m =
(n m)^(1+ζ)` the physical scale `S.B (N m)` is at least `c √m m^ε` for fixed
`c, ε > 0`.
-/
module

public import TetrominoDeposition.Gaussian.FlatMixedTarget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

universe u

namespace TetrominoDeposition.Gaussian

open Graphical Cell

namespace FlatProof

/-- Horizon `n^(1+ζ)` as a `Time` (nonnegative real). -/
def horizonOf (ζ : ℝ) (n : ℕ) : Time := ((n : ℝ) ^ (1 + ζ)).toNNReal

lemma horizonOf_coe (ζ : ℝ) (n : ℕ) : ((horizonOf ζ n : Time) : ℝ) = (n : ℝ) ^ (1 + ζ) :=
  Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)

lemma rpow_sq {x : ℝ} (hx : 0 < x) (p : ℝ) : (x ^ p) ^ 2 = x ^ (2 * p) := by
  rw [pow_two, ← Real.rpow_add hx]
  congr 1
  ring

lemma rpow_mul_rev {x : ℝ} (hx : 0 < x) (p q : ℝ) : (x ^ p) ^ q = x ^ (p * q) :=
  (Real.rpow_mul hx.le p q).symm

lemma B_lower {S : Shells.Variables.Scales} {v : ℝ → ℝ} (hP : S.Physical v)
    {s t : ℝ} (hs : S.t₀ ≤ s) (hst : s ≤ t) :
    (S.B s / S.R) * (t / s) ^ S.a ≤ S.B t := by
  have hs0 : 0 < S.B s := hP.pos s (lt_of_lt_of_le (by linarith [hP.t₀_ge]) hs)
  have h := (hP.ratios s t hs hst).1
  have hmul := mul_le_mul_of_nonneg_right h hs0.le
  have heq : (t / s) ^ S.a / S.R * S.B s = (S.B s / S.R) * (t / s) ^ S.a := by ring
  rw [div_mul_cancel₀ _ hs0.ne'] at hmul
  rw [heq] at hmul
  exact hmul

lemma B_upper {S : Shells.Variables.Scales} {v : ℝ → ℝ} (hP : S.Physical v)
    {s t : ℝ} (hs : S.t₀ ≤ s) (hst : s ≤ t) :
    S.B t ≤ S.B s * S.R * (t / s) ^ S.b := by
  have hs0 : 0 < S.B s := hP.pos s (lt_of_lt_of_le (by linarith [hP.t₀_ge]) hs)
  have h := (hP.ratios s t hs hst).2.1
  have hmul := mul_le_mul_of_nonneg_right h hs0.le
  rw [div_mul_cancel₀ _ hs0.ne'] at hmul
  exact hmul.trans_eq (by ring)

lemma W_power_bounds {S : Shells.Variables.Scales} {v : ℝ → ℝ} (hP : S.Physical v)
    {s₀ t : ℝ} (hs₀t₀ : S.t₀ ≤ s₀) (hs₀0 : 0 < s₀) (hst : s₀ ≤ t) :
    ((S.B s₀ / S.R) ^ 2 / (s₀ ^ (2 * S.a))) * t ^ (2 * S.a) ≤ (S.B t) ^ 2 ∧
      (S.B t) ^ 2 ≤ ((S.B s₀ * S.R) ^ 2 / (s₀ ^ (2 * S.b))) * t ^ (2 * S.b) := by
  have ht0 : 0 < t := lt_of_lt_of_le hs₀0 hst
  have hBt0 : 0 < S.B t := hP.pos t (lt_of_lt_of_le (by linarith [hP.t₀_ge]) (hs₀t₀.trans hst))
  have hr0 : 0 < t / s₀ := div_pos ht0 hs₀0
  have hBs₀ : 0 < S.B s₀ := hP.pos s₀ (lt_of_lt_of_le (by linarith [hP.t₀_ge]) hs₀t₀)
  have hR0 : 0 < S.R := lt_of_lt_of_le one_pos hP.R_ge
  have hlo := B_lower hP hs₀t₀ hst
  have hhi := B_upper hP hs₀t₀ hst
  have hsqlo := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (S.B s₀ / S.R) * (t / s₀) ^ S.a) hlo 2
  have hsqhi := pow_le_pow_left₀ hBt0.le hhi 2
  have heq_lo : ((S.B s₀ / S.R) * (t / s₀) ^ S.a) ^ 2 =
      ((S.B s₀ / S.R) ^ 2 / (s₀ ^ (2 * S.a))) * t ^ (2 * S.a) := by
    rw [mul_pow, rpow_sq hr0, Real.div_rpow ht0.le hs₀0.le]
    ring
  have heq_hi : (S.B s₀ * S.R * (t / s₀) ^ S.b) ^ 2 =
      ((S.B s₀ * S.R) ^ 2 / (s₀ ^ (2 * S.b))) * t ^ (2 * S.b) := by
    rw [mul_pow, mul_pow, rpow_sq hr0, Real.div_rpow ht0.le hs₀0.le]
    ring
  constructor
  · rw [heq_lo] at hsqlo
    exact hsqlo
  · rw [heq_hi] at hsqhi
    exact hsqhi

/-- The explicit scale and horizon schedule with its eventual properties. -/
lemma scale_choice {S : Shells.Variables.Scales} {v : ℝ → ℝ} {ζ : ℝ}
    (hP : S.Physical v) (hζ : 0 < ζ) :
    ∃ (n : ℕ → ℕ) (ε cB : ℝ), 0 < ε ∧ 0 < cB ∧
      Tendsto (fun m : ℕ => ((horizonOf ζ (n m) : Time) : ℝ)) atTop atTop ∧
      (∀ᶠ m : ℕ in atTop,
        cB * Real.sqrt m * (m : ℝ) ^ ε ≤ S.B (horizonOf ζ (n m) : Time)) ∧
      (∀ᶠ m : ℕ in atTop,
        (m : ℝ) ≤ S.W (n m) ∧ 2 * (m : ℝ) ≤ (n m : ℝ) ∧ S.t₀ ≤ (n m : ℝ) ∧ 1 ≤ n m) := by
  set s₀ : ℝ := max S.t₀ 1 with hs₀def
  have hs₀t₀ : S.t₀ ≤ s₀ := le_max_left _ _
  have hs₀1 : (1 : ℝ) ≤ s₀ := le_max_right _ _
  have hs₀0 : 0 < s₀ := lt_of_lt_of_le one_pos hs₀1
  have hBs₀ : 0 < S.B s₀ := hP.pos s₀ (by linarith [hP.t₀_ge])
  have hR : (1 : ℝ) ≤ S.R := hP.R_ge
  have hR0 : 0 < S.R := lt_of_lt_of_le one_pos hR
  have ha : 0 < S.a := hP.a_pos
  have hab : S.a < S.b := hP.ab
  have hb : S.b < 1 / 2 := hP.b_lt
  set θ : ℝ := 1 / S.a with hθdef
  have hθpos : 0 < θ := by rw [hθdef]; exact div_pos one_pos ha
  have h2aθ : 1 < 2 * S.a * θ := by
    rw [hθdef]
    have he : 2 * S.a * (1 / S.a) = 2 := by
      field_simp
    linarith only [he]
  set n : ℕ → ℕ := fun m => ⌈(m : ℝ) ^ θ⌉₊ with hndef
  have hn_ge_rpow : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ θ ≤ (n m : ℝ) := by
    intro m hm
    exact Nat.le_ceil _
  have hpow_t : Tendsto (fun m : ℕ => (m : ℝ) ^ θ) atTop atTop := by
    simpa only [Function.comp_def] using
      (tendsto_rpow_atTop hθpos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hn_tend : Tendsto (fun m : ℕ => (n m : ℝ)) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [hpow_t.eventually_ge_atTop b] with m hm
    exact hm.trans (Nat.le_ceil _)
  have hs₀_le_ev : ∀ᶠ m : ℕ in atTop, s₀ ≤ (n m : ℝ) := by
    filter_upwards [hpow_t.eventually_ge_atTop s₀] with m hm
    exact hm.trans (Nat.le_ceil _)
  set C_l : ℝ := (S.B s₀ / S.R) ^ 2 / (s₀ ^ (2 * S.a)) with hCl_def
  set C_u : ℝ := (S.B s₀ * S.R) ^ 2 / (s₀ ^ (2 * S.b)) with hCu_def
  have hCl_pos : 0 < C_l := by rw [hCl_def]; positivity
  have hCu_pos : 0 < C_u := by rw [hCu_def]; positivity
  have hW_bounds_ev : ∀ᶠ m : ℕ in atTop,
      C_l * (n m : ℝ) ^ (2 * S.a) ≤ (S.B (n m : ℝ)) ^ 2 ∧
        (S.B (n m : ℝ)) ^ 2 ≤ C_u * (n m : ℝ) ^ (2 * S.b) := by
    filter_upwards [hs₀_le_ev] with m hst
    exact W_power_bounds hP hs₀t₀ hs₀0 hst
  have hWpow_neg_t : Tendsto (fun m : ℕ => (n m : ℝ) ^ (-(1 - 2 * S.b))) atTop (𝓝 0) := by
    have h0 := tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 - 2 * S.b)
    simpa only [Function.comp_def] using h0.comp hn_tend
  have hsmall_ev : ∀ᶠ m : ℕ in atTop, C_u * (n m : ℝ) ^ (-(1 - 2 * S.b)) < 1 / 4 := by
    have hlim : Tendsto (fun m : ℕ => C_u * (n m : ℝ) ^ (-(1 - 2 * S.b))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C_u)).mul hWpow_neg_t
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim (1 / 4) (by norm_num)
    filter_upwards [eventually_ge_atTop N₀] with m hm
    have h := hN₀ m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hpow2a_t : Tendsto (fun m : ℕ => (m : ℝ) ^ (2 * S.a * θ - 1)) atTop atTop := by
    simpa only [Function.comp_def] using
      (tendsto_rpow_atTop (by linarith : 0 < 2 * S.a * θ - 1)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hmain_ev : ∀ᶠ m : ℕ in atTop,
      ((S.R)⁻¹ * Real.sqrt m * (m : ℝ) ^ (θ * (ζ * S.a)) ≤
          S.B (horizonOf ζ (n m) : Time)) ∧
        ((m : ℝ) ≤ S.W (n m) ∧ 2 * (m : ℝ) ≤ (n m : ℝ) ∧ S.t₀ ≤ (n m : ℝ) ∧ 1 ≤ n m) := by
    filter_upwards [hW_bounds_ev, hsmall_ev, hpow2a_t.eventually_ge_atTop (1 / C_l),
      hs₀_le_ev, eventually_ge_atTop (1 : ℕ)] with m hWb hsm hbg hst hm1
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hm0 : (0 : ℝ) < m := lt_of_lt_of_le one_pos hmR
    have hn1 : 1 ≤ n m := by
      have h := hn_ge_rpow m hm1
      have hpos : (0 : ℝ) < (m : ℝ) ^ θ := Real.rpow_pos_of_pos hm0 θ
      have : (0 : ℝ) < (n m : ℝ) := lt_of_lt_of_le hpos h
      exact_mod_cast this
    have hn0 : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hn1
    have hBkn : 0 < S.B (n m : ℝ) := hP.pos (n m : ℝ) hn0
    have hn1R : (1 : ℝ) ≤ (n m : ℝ) := by exact_mod_cast hn1
    have hW_eq : S.W (n m) = (S.B (n m : ℝ)) ^ 2 := rfl
    -- (m:ℝ) ≤ C_l * (n m)^(2a)
    have hnr := hn_ge_rpow m hm1
    have hpowle : ((m : ℝ) ^ θ) ^ (2 * S.a) ≤ ((n m : ℝ)) ^ (2 * S.a) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hm0.le _) hnr (by positivity)
    rw [rpow_mul_rev hm0] at hpowle
    have hexp : θ * (2 * S.a) = 2 * S.a * θ := by ring
    rw [hexp] at hpowle
    have hCl0 := hCl_pos.ne'
    have hCmul := mul_le_mul_of_nonneg_left hbg hCl_pos.le
    have hc1 : C_l * (1 / C_l) = 1 := by field_simp
    rw [hc1] at hCmul
    have hCmul2 := mul_le_mul_of_nonneg_left hCmul hm0.le
    have hpp : (m : ℝ) * (m : ℝ) ^ (2 * S.a * θ - 1) = (m : ℝ) ^ (2 * S.a * θ) := by
      nth_rewrite 1 [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm0]
      congr 1
      ring
    have hring : (m : ℝ) * (C_l * (m : ℝ) ^ (2 * S.a * θ - 1)) =
        C_l * ((m : ℝ) * (m : ℝ) ^ (2 * S.a * θ - 1)) := by ring
    rw [hring, hpp, mul_one] at hCmul2
    have hm_le_Cln : (m : ℝ) ≤ C_l * (n m : ℝ) ^ (2 * S.a) :=
      hCmul2.trans (mul_le_mul_of_nonneg_left hpowle hCl_pos.le)
    have hmW : (m : ℝ) ≤ (S.B (n m : ℝ)) ^ 2 := hm_le_Cln.trans hWb.1
    -- 2m ≤ n from W upper and hsm
    have hsm' : C_u * (n m : ℝ) ^ (2 * S.b - 1) < 1 / 4 := by
      have he : (-(1 - 2 * S.b)) = 2 * S.b - 1 := by ring
      rwa [he] at hsm
    have hmul_n := mul_lt_mul_of_pos_right hsm' hn0
    have hppb : ((n m : ℝ) ^ (2 * S.b - 1)) * (n m : ℝ) = (n m : ℝ) ^ (2 * S.b) := by
      nth_rewrite 2 [← Real.rpow_one (n m : ℝ)]
      rw [← Real.rpow_add hn0]
      congr 1
      ring
    have hringb : (C_u * (n m : ℝ) ^ (2 * S.b - 1)) * (n m : ℝ) =
        C_u * (((n m : ℝ) ^ (2 * S.b - 1)) * (n m : ℝ)) := by ring
    rw [hringb, hppb] at hmul_n
    have hm_le_Cun : (m : ℝ) ≤ C_u * (n m : ℝ) ^ (2 * S.b) := hmW.trans hWb.2
    have h2m_le_n : 2 * (m : ℝ) ≤ (n m : ℝ) := by
      linarith only [hmul_n, hm_le_Cun]
    -- B(N) lower
    have hsqR : Real.sqrt m ≤ S.B (n m : ℝ) := by
      have h := Real.sqrt_le_sqrt hmW
      rwa [Real.sqrt_sq hBkn.le] at h
    have hs_le_t : (n m : ℝ) ≤ (n m : ℝ) ^ (1 + ζ) := by
      have h := Real.rpow_le_rpow_of_exponent_le hn1R (by linarith : (1 : ℝ) ≤ 1 + ζ)
      rwa [Real.rpow_one] at h
    have hstT : S.t₀ ≤ (n m : ℝ) := hs₀t₀.trans hst
    have hBN := B_lower hP hstT hs_le_t
    have hdiv : ((n m : ℝ) ^ (1 + ζ)) / (n m : ℝ) = (n m : ℝ) ^ ζ := by
      rw [Real.rpow_add hn0, Real.rpow_one]
      exact mul_div_cancel_left₀ _ hn0.ne'
    rw [hdiv, rpow_mul_rev hn0] at hBN
    have hn_pow_le : (m : ℝ) ^ (θ * (ζ * S.a)) ≤ (n m : ℝ) ^ (ζ * S.a) := by
      have hp1 := Real.rpow_le_rpow (Real.rpow_nonneg hm0.le θ) hnr (by positivity : (0 : ℝ) ≤ ζ * S.a)
      rwa [rpow_mul_rev hm0] at hp1
    have hBdiv : Real.sqrt m * (S.R)⁻¹ ≤ S.B (n m : ℝ) * (S.R)⁻¹ :=
      mul_le_mul_of_nonneg_right hsqR (inv_nonneg.mpr hR0.le)
    have hcomb := mul_le_mul hBdiv hn_pow_le (Real.rpow_nonneg hm0.le _) (by positivity)
    rw [horizonOf_coe]
    refine ⟨?_, ⟨by rw [hW_eq]; exact hmW, h2m_le_n, hstT, hn1⟩⟩
    calc (S.R)⁻¹ * Real.sqrt m * (m : ℝ) ^ (θ * (ζ * S.a))
        = (Real.sqrt m * (S.R)⁻¹) * (m : ℝ) ^ (θ * (ζ * S.a)) := by ring
      _ ≤ (S.B (n m : ℝ) * (S.R)⁻¹) * (n m : ℝ) ^ (ζ * S.a) := hcomb
      _ = (S.B (n m : ℝ) / S.R) * (n m : ℝ) ^ (ζ * S.a) := by rw [div_eq_mul_inv]
      _ ≤ S.B ((n m : ℝ) ^ (1 + ζ)) := hBN
  refine ⟨n, θ * (ζ * S.a), (S.R)⁻¹, by positivity, inv_pos.mpr hR0, ?_, ?_, ?_⟩
  · simp only [horizonOf_coe]
    simpa only [Function.comp_def] using
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 + ζ)).comp hn_tend
  · exact hmain_ev.mono fun m h => h.1
  · exact hmain_ev.mono fun m h => h.2

end FlatProof

end TetrominoDeposition.Gaussian

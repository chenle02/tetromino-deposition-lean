/-
Le Chen. First-crossing scale schedule for G02: `n m` is the least natural index with `N₀ ≤ k`
and `m ≤ S.W k`. Minimality at `n m - 1` and the ratio bound give `S.W (n m) ≤ C_W m`, while
`S.W (n m) ≤ C_u n^(2b)` and `b < 1/2` give `2m ≤ n m` eventually. The common horizon `N m =
(n m)^(1+ζ)` then has `cB √m m^ε ≤ S.B (N m)` for fixed `cB, ε > 0`.
-/
module

public import TetrominoDeposition.Gaussian.FlatMixed.Scales
import TetrominoDeposition.Gaussian.FlatMixed.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology Classical

universe u

namespace TetrominoDeposition.Gaussian

open Graphical Cell

namespace FlatProof

/-- The first-crossing schedule with common horizon and width bounds. -/
lemma crossing_choice {S : Shells.Variables.Scales} {v : ℝ → ℝ} {ζ : ℝ}
    (hP : S.Physical v) (hζ : 0 < ζ) :
    ∃ (n : ℕ → ℕ) (ε cB C_W : ℝ), 0 < ε ∧ 0 < cB ∧ 0 < C_W ∧
      Tendsto (fun m : ℕ => ((horizonOf ζ (n m) : Time) : ℝ)) atTop atTop ∧
      (∀ᶠ m : ℕ in atTop,
        cB * Real.sqrt m * (m : ℝ) ^ ε ≤ S.B (horizonOf ζ (n m) : Time)) ∧
      (∀ᶠ m : ℕ in atTop,
        (m : ℝ) ≤ S.W (n m) ∧ S.W (n m) ≤ C_W * (m : ℝ) ∧ 2 * (m : ℝ) ≤ (n m : ℝ) ∧
          S.t₀ ≤ (n m : ℝ) ∧ 1 ≤ n m) := by
  classical
  set s₀ : ℝ := max S.t₀ 1 with hs₀def
  have hs₀t₀ : S.t₀ ≤ s₀ := le_max_left _ _
  have hs₀1 : (1 : ℝ) ≤ s₀ := le_max_right _ _
  have hs₀0 : 0 < s₀ := lt_of_lt_of_le one_pos hs₀1
  have hBs₀ : 0 < S.B s₀ := hP.pos s₀ (by linarith [hP.t₀_ge])
  have hR : (1 : ℝ) ≤ S.R := hP.R_ge
  have hR0 : 0 < S.R := lt_of_lt_of_le one_pos hR
  have ha : 0 < S.a := hP.a_pos
  have hb_pos : 0 < S.b := lt_trans ha hP.ab
  have hb : S.b < 1 / 2 := hP.b_lt
  have h2a : 0 < 2 * S.a := by positivity
  have h2b : 0 < 2 * S.b := by positivity
  set N₀ : ℕ := ⌈s₀⌉₊ with hN₀def
  have hs₀_le_N₀ : s₀ ≤ (N₀ : ℝ) := Nat.le_ceil _
  have hN₀1 : 1 ≤ N₀ := by
    have h : (1 : ℝ) ≤ (N₀ : ℝ) := le_trans hs₀1 hs₀_le_N₀
    exact_mod_cast h
  have hW_eq (k : ℕ) : S.W k = (S.B (k : ℝ)) ^ 2 := rfl
  set C_l : ℝ := (S.B s₀ / S.R) ^ 2 / (s₀ ^ (2 * S.a)) with hCl_def
  set C_u : ℝ := (S.B s₀ * S.R) ^ 2 / (s₀ ^ (2 * S.b)) with hCu_def
  have hCl_pos : 0 < C_l := by rw [hCl_def]; positivity
  have hCu_pos : 0 < C_u := by rw [hCu_def]; positivity
  set C_W : ℝ := (S.R * (2 : ℝ) ^ S.b) ^ 2 with hCW_def
  have hCW_pos : 0 < C_W := by rw [hCW_def]; positivity
  have hpow2a_nat : Tendsto (fun k : ℕ => C_l * (k : ℝ) ^ (2 * S.a)) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    have hp : Tendsto (fun k : ℕ => (k : ℝ) ^ (2 * S.a)) atTop atTop :=
      (tendsto_rpow_atTop h2a).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [hp.eventually_ge_atTop (b / C_l)] with k hk
    have hmul := mul_le_mul_of_nonneg_left hk hCl_pos.le
    have he : C_l * (b / C_l) = b := by field_simp
    rw [he] at hmul
    exact hmul
  have hex (m : ℕ) : ∃ k : ℕ, N₀ ≤ k ∧ (m : ℝ) ≤ S.W k := by
    have hcomb : ∀ᶠ k : ℕ in atTop, (m : ℝ) ≤ C_l * (k : ℝ) ^ (2 * S.a) ∧ N₀ ≤ k :=
      (hpow2a_nat.eventually_ge_atTop (m : ℝ)).and (eventually_ge_atTop N₀)
    obtain ⟨k, hkC, hkN⟩ := hcomb.exists
    refine ⟨k, hkN, ?_⟩
    have hst : s₀ ≤ (k : ℝ) := le_trans hs₀_le_N₀ (by exact_mod_cast hkN)
    have hl := (W_power_bounds hP hs₀t₀ hs₀0 hst).1
    rw [← hW_eq k] at hl
    exact hkC.trans hl
  set n : ℕ → ℕ := fun m => Nat.find (hex m) with hndef
  have hn_spec (m : ℕ) : N₀ ≤ n m ∧ (m : ℝ) ≤ S.W (n m) := Nat.find_spec (hex m)
  have hN₀_lt_ev : ∀ᶠ m : ℕ in atTop, N₀ < n m := by
    have hcast_t : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [Filter.tendsto_atTop.1 hcast_t (S.W N₀ + 1)] with m hm
    have hnotP : ¬ (N₀ ≤ N₀ ∧ (m : ℝ) ≤ S.W N₀) := by
      intro hp
      linarith only [hp.2, hm]
    have hne : n m ≠ N₀ := by
      intro heq
      apply hnotP
      have h := hn_spec m
      rwa [heq] at h
    have hle := (hn_spec m).1
    omega
  have hn_pair_ev : ∀ᶠ m : ℕ in atTop,
      S.W (n m) ≤ C_W * (m : ℝ) ∧ (m : ℝ) ≤ C_u * (n m : ℝ) ^ (2 * S.b) := by
    filter_upwards [hN₀_lt_ev] with m hN0m
    have hprevN : N₀ ≤ n m - 1 := by omega
    have hlt : n m - 1 < n m := by omega
    have hnotmin : ¬ (N₀ ≤ n m - 1 ∧ (m : ℝ) ≤ S.W (n m - 1 : ℕ)) :=
      Nat.find_min (hex m) hlt
    have hWprev : S.W (n m - 1 : ℕ) < (m : ℝ) :=
      lt_of_not_ge fun h => hnotmin ⟨hprevN, h⟩
    have h1s : 1 ≤ n m - 1 := le_trans hN₀1 hprevN
    have hs0R : 0 < ((n m - 1 : ℕ) : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h1s
    have hs1R : (1 : ℝ) ≤ ((n m - 1 : ℕ) : ℝ) := by exact_mod_cast h1s
    have hs_ge : s₀ ≤ ((n m - 1 : ℕ) : ℝ) :=
      le_trans hs₀_le_N₀ (by exact_mod_cast hprevN)
    have hs_le_t : ((n m - 1 : ℕ) : ℝ) ≤ (n m : ℝ) := by exact_mod_cast (Nat.sub_le (n m) 1)
    have hts_eq : (n m : ℝ) = ((n m - 1 : ℕ) : ℝ) + 1 := by
      have he : n m - 1 + 1 = n m := by omega
      exact_mod_cast he.symm
    have hts2 : (n m : ℝ) / ((n m - 1 : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hs0R]
      linarith only [hts_eq, hs1R]
    have hrpow_le : ((n m : ℝ) / ((n m - 1 : ℕ) : ℝ)) ^ S.b ≤ (2 : ℝ) ^ S.b :=
      Real.rpow_le_rpow (by positivity) hts2 hb_pos.le
    have hBs0 : 0 < S.B ((n m - 1 : ℕ) : ℝ) := hP.pos _ (by linarith)
    have hBt0 : 0 < S.B (n m : ℝ) := hP.pos _ (by linarith)
    have hBchain : S.B (n m : ℝ) ≤ S.B ((n m - 1 : ℕ) : ℝ) * (S.R * (2 : ℝ) ^ S.b) := by
      calc S.B (n m : ℝ) ≤ S.B ((n m - 1 : ℕ) : ℝ) * S.R * ((n m : ℝ) / ((n m - 1 : ℕ) : ℝ)) ^ S.b :=
            B_upper hP (le_trans hs₀t₀ hs_ge) hs_le_t
        _ ≤ S.B ((n m - 1 : ℕ) : ℝ) * S.R * (2 : ℝ) ^ S.b :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        _ = S.B ((n m - 1 : ℕ) : ℝ) * (S.R * (2 : ℝ) ^ S.b) := by ring
    have hsq := pow_le_pow_left₀ hBt0.le hBchain 2
    rw [mul_pow] at hsq
    rw [← hW_eq (n m - 1)] at hsq
    rw [← hW_eq (n m)] at hsq
    have hWlow : S.W (n m - 1 : ℕ) ≤ (m : ℝ) := le_of_lt hWprev
    have hWup : S.W (n m) ≤ C_W * (m : ℝ) := by
      calc S.W (n m) ≤ S.W (n m - 1 : ℕ) * C_W := hsq
        _ ≤ (m : ℝ) * C_W := mul_le_mul_of_nonneg_right hWlow hCW_pos.le
        _ = C_W * (m : ℝ) := by ring
    have hst : s₀ ≤ (n m : ℝ) := le_trans hs₀_le_N₀ (by exact_mod_cast hN0m.le)
    have hmW : (m : ℝ) ≤ S.W (n m) := (hn_spec m).2
    have hu := (W_power_bounds hP hs₀t₀ hs₀0 hst).2
    rw [hW_eq (n m)] at hmW
    exact ⟨hWup, hmW.trans hu⟩
  have hdiv_t : Tendsto (fun m : ℕ => (m : ℝ) / C_u) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    have hcast_t : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [Filter.tendsto_atTop.1 hcast_t (b * C_u)] with m hm
    rw [le_div_iff₀ hCu_pos]
    linarith only [hm]
  have hn_lower_ev : ∀ᶠ m : ℕ in atTop, ((m : ℝ) / C_u) ^ (1 / (2 * S.b)) ≤ (n m : ℝ) := by
    filter_upwards [hn_pair_ev, eventually_ge_atTop (1 : ℕ)] with m hm hm1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hdiv : (m : ℝ) / C_u ≤ (n m : ℝ) ^ (2 * S.b) := by
      rw [div_le_iff₀ hCu_pos]
      linarith only [hm.2]
    have hrp := Real.rpow_le_rpow (div_pos hm0 hCu_pos).le hdiv (by positivity : (0 : ℝ) ≤ 1 / (2 * S.b))
    have hN1 : 1 ≤ n m := le_trans hN₀1 (hn_spec m).1
    have hNpow0 : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN1
    have he : ((n m : ℝ) ^ (2 * S.b)) ^ (1 / (2 * S.b)) = (n m : ℝ) := by
      rw [← Real.rpow_mul hNpow0.le]
      simp only [mul_one_div, div_self h2b.ne', Real.rpow_one]
    rwa [he] at hrp
  have hn_tend : Tendsto (fun m : ℕ => (n m : ℝ)) atTop atTop := by
    have hfrac_t : Tendsto (fun m : ℕ => ((m : ℝ) / C_u) ^ (1 / (2 * S.b))) atTop atTop := by
      simpa only [Function.comp_def] using
        (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * S.b))).comp hdiv_t
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [hfrac_t.eventually_ge_atTop b, hn_lower_ev] with m hf hl
    exact hf.trans hl
  have hWpow_neg_t : Tendsto (fun m : ℕ => (n m : ℝ) ^ (-(1 - 2 * S.b))) atTop (𝓝 0) := by
    have h0 := tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 - 2 * S.b)
    simpa only [Function.comp_def] using h0.comp hn_tend
  have hsmall_ev : ∀ᶠ m : ℕ in atTop, C_u * (n m : ℝ) ^ (-(1 - 2 * S.b)) < 1 / 4 := by
    have hlim : Tendsto (fun m : ℕ => C_u * (n m : ℝ) ^ (-(1 - 2 * S.b))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C_u)).mul hWpow_neg_t
    obtain ⟨N₀', hN₀'⟩ := Metric.tendsto_atTop.mp hlim (1 / 4) (by norm_num)
    filter_upwards [eventually_ge_atTop N₀'] with m hm
    have h := hN₀' m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have h2m_ev : ∀ᶠ m : ℕ in atTop, 2 * (m : ℝ) ≤ (n m : ℝ) := by
    filter_upwards [hsmall_ev, hn_pair_ev, eventually_ge_atTop (1 : ℕ)] with m hsm hpair hm1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hN1 : 1 ≤ n m := le_trans hN₀1 (hn_spec m).1
    have hn0 : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN1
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
    linarith only [hmul_n, hpair.2]
  set eB : ℝ := (1 / (2 * S.b)) * (ζ * S.a) with heBdef
  have heBpos : 0 < eB := by rw [heBdef]; positivity
  have hC_u_eB : (0 : ℝ) < C_u ^ eB := Real.rpow_pos_of_pos hCu_pos eB
  have hB_ev : ∀ᶠ m : ℕ in atTop,
      ((S.R)⁻¹ * (C_u ^ eB)⁻¹) * Real.sqrt m * (m : ℝ) ^ eB ≤
        S.B (horizonOf ζ (n m) : Time) := by
    filter_upwards [hn_lower_ev, hN₀_lt_ev, eventually_ge_atTop (1 : ℕ)] with m hnlow hN0m hm1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hn1 : 1 ≤ n m := le_trans hN₀1 hN0m.le
    have hn1R : (1 : ℝ) ≤ (n m : ℝ) := by exact_mod_cast hn1
    have hn0 : (0 : ℝ) < (n m : ℝ) := by linarith
    have hBkn : 0 < S.B (n m : ℝ) := hP.pos (n m : ℝ) hn0
    have hNle : (N₀ : ℝ) ≤ (n m : ℝ) := by exact_mod_cast hN0m.le
    have hstT : S.t₀ ≤ (n m : ℝ) := by linarith only [hs₀t₀, hs₀_le_N₀, hNle]
    have hmW : (m : ℝ) ≤ (S.B (n m : ℝ)) ^ 2 := by
      have hmW' := (hn_spec m).2
      rwa [hW_eq (n m)] at hmW'
    have hsqR : Real.sqrt m ≤ S.B (n m : ℝ) := by
      have h := Real.sqrt_le_sqrt hmW
      rwa [Real.sqrt_sq hBkn.le] at h
    have hs_le_t : (n m : ℝ) ≤ (n m : ℝ) ^ (1 + ζ) := by
      have h := Real.rpow_le_rpow_of_exponent_le hn1R (by linarith : (1 : ℝ) ≤ 1 + ζ)
      rwa [Real.rpow_one] at h
    have hBN := B_lower hP hstT hs_le_t
    have hdiv : ((n m : ℝ) ^ (1 + ζ)) / (n m : ℝ) = (n m : ℝ) ^ ζ := by
      rw [Real.rpow_add hn0, Real.rpow_one]
      exact mul_div_cancel_left₀ _ hn0.ne'
    rw [hdiv, rpow_mul_rev hn0, div_eq_mul_inv] at hBN
    have hn_pow_le : (m : ℝ) ^ eB * (C_u ^ eB)⁻¹ ≤ (n m : ℝ) ^ (ζ * S.a) := by
      have hp1 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((m : ℝ) / C_u) ^ (1 / (2 * S.b)))
        hnlow (by positivity : (0 : ℝ) ≤ ζ * S.a)
      rw [rpow_mul_rev (div_pos hm0 hCu_pos)] at hp1
      rw [Real.div_rpow hm0.le hCu_pos.le] at hp1
      have he : (1 / (2 * S.b)) * (ζ * S.a) = eB := rfl
      rw [he] at hp1
      rwa [div_eq_mul_inv] at hp1
    have hBdiv : Real.sqrt m * (S.R)⁻¹ ≤ S.B (n m : ℝ) * (S.R)⁻¹ :=
      mul_le_mul_of_nonneg_right hsqR (inv_nonneg.mpr hR0.le)
    have hcomb := mul_le_mul hBdiv hn_pow_le (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ eB * (C_u ^ eB)⁻¹)
      (by positivity : (0 : ℝ) ≤ S.B (n m : ℝ) * (S.R)⁻¹)
    rw [horizonOf_coe]
    have hringL : ((S.R)⁻¹ * (C_u ^ eB)⁻¹) * Real.sqrt m * (m : ℝ) ^ eB =
        (Real.sqrt m * (S.R)⁻¹) * ((m : ℝ) ^ eB * (C_u ^ eB)⁻¹) := by ring
    rw [hringL]
    exact hcomb.trans hBN
  refine ⟨n, eB, (S.R)⁻¹ * (C_u ^ eB)⁻¹, C_W, heBpos, ?_, hCW_pos, ?_, hB_ev, ?_⟩
  · positivity
  · have hcoe : (fun m : ℕ => ((horizonOf ζ (n m) : Time) : ℝ)) =
        fun m : ℕ => (n m : ℝ) ^ (1 + ζ) := by
      funext m
      exact horizonOf_coe ζ (n m)
    rw [hcoe]
    simpa only [Function.comp_def] using
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 + ζ)).comp hn_tend
  · filter_upwards [h2m_ev, hN₀_lt_ev, hn_pair_ev] with m h2m hNm hpair
    refine ⟨(hn_spec m).2, hpair.1, h2m, ?_, le_trans hN₀1 hNm.le⟩
    have hNle : (N₀ : ℝ) ≤ (n m : ℝ) := by exact_mod_cast hNm.le
    linarith only [hs₀t₀, hs₀_le_N₀, hNle]

end FlatProof

end TetrominoDeposition.Gaussian

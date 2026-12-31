/-
Le Chen. Unit 1 of T:power-velocity, first part: E:power-velocity-width at every fraction in
(0,1]. The slope of the horizon at the age T is at least c/(B log(2+T)^8), where B is the
envelope at T. The constants are chosen before the fraction, the realization and the slope.
Book, Chapter 14.
-/
module

public import TetrominoDeposition.Mix.AgesInputs
public import TetrominoDeposition.Mix.AgesUniform
public import TetrominoDeposition.Mix.LogTarget
public import TetrominoDeposition.Mix.PowerTarget
import TetrominoDeposition.Ages.Curvature
import TetrominoDeposition.Ages.Cutoff
import TetrominoDeposition.Ages.Envelope
import TetrominoDeposition.Mix.ModulusBend

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.PowerVelocity

open Ages Ages.Diagram Ages.SpeedInputProof AgesAll

universe u

/-- The logarithm at the age T^p is at most p+1 times the logarithm at T. -/
lemma log_later {T p : ℝ} (hT : 2 ≤ T) (hp : 1 ≤ p) :
    Real.log (2 + T ^ p) ≤ (p + 1) * Real.log (2 + T) := by
  have h0 : 0 < T := by linarith
  have h1 : T ≤ T ^ p := Real.self_le_rpow_of_one_le (by linarith) hp
  have h2 : 2 + T ^ p ≤ (2 + T) ^ (p + 1) := by
    calc 2 + T ^ p ≤ T ^ p * T := by nlinarith
      _ = T ^ (p + 1) := (Real.rpow_add_one h0.ne' p).symm
      _ ≤ _ := Real.rpow_le_rpow h0.le (by linarith) (by linarith)
  calc Real.log (2 + T ^ p) ≤ Real.log ((2 + T) ^ (p + 1)) := Real.log_le_log (by linarith) h2
    _ = _ := Real.log_rpow (by linarith) _

lemma one_le_age_log {T : ℝ} (hT : 2 ≤ T) : 1 ≤ Real.log (2 + T) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- If n is at least K B² L^8, the logarithmic lower bound puts the spread J above 4B. -/
lemma spread_large {B L M J c q K n : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ L) (hM : 0 < M)
    (hML : M ≤ q * L) (hJ : 0 ≤ J) (hc : 0 < c) (hK : 2 ≤ K) (hq : 40 * q ^ 8 ≤ c * K)
    (hn : K * B ^ 2 * L ^ 8 ≤ n) (h : c * (n - 1) * (1 / M ^ 4) ^ 2 ≤ J * (1 + J)) :
    4 * B ≤ J := by
  by_contra! hlt
  have hP : 1 ≤ B ^ 2 * L ^ 8 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ hL)
  have h1 : K * (B ^ 2 * L ^ 8) / 2 ≤ n - 1 := by nlinarith
  have h2 : J * (1 + J) < 20 * B ^ 2 := by nlinarith
  have h3 : M ^ 8 ≤ q ^ 8 * L ^ 8 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hM.le hML 8
  have h4 : c * (n - 1) ≤ J * (1 + J) * M ^ 8 := by
    have e : (1 / M ^ 4) ^ 2 = 1 / M ^ 8 := by rw [div_pow, one_pow, ← pow_mul]
    rwa [e, mul_one_div, div_le_iff₀ (by positivity)] at h
  have h5 : J * (1 + J) * M ^ 8 < 20 * B ^ 2 * (q ^ 8 * L ^ 8) :=
    (mul_lt_mul_of_pos_right h2 (by positivity)).trans_le
      (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h6 : c * (K * (B ^ 2 * L ^ 8) / 2) ≤ c * (n - 1) := mul_le_mul_of_nonneg_left h1 hc.le
  have h7 := mul_le_mul_of_nonneg_right hq (zero_le_one.trans hP)
  linarith

/-- The number of sites fits the later age. -/
lemma sites_fit (E : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, E * T * Real.log (2 + T) ^ 8 ≤ c * T ^ 2 := by
  have h : Tendsto (fun T : ℝ => Real.log (2 + T) ^ 8 / (2 + T)) atTop (nhds 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 8 one_ne_zero).comp
      (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
    simpa [Function.comp_def] using this
  have hd : 0 < c / (2 * (|E| + 1)) := by positivity
  filter_upwards [h.eventually_lt_const hd, eventually_ge_atTop 2] with T h1 h2
  rw [div_lt_iff₀ (by linarith)] at h1
  have hE : E ≤ |E| + 1 := (le_abs_self E).trans (by linarith)
  have h3 : (|E| + 1) * Real.log (2 + T) ^ 8 ≤ c * T := by
    calc (|E| + 1) * Real.log (2 + T) ^ 8
        ≤ (|E| + 1) * (c / (2 * (|E| + 1)) * (2 + T)) := by gcongr
      _ = c * (2 + T) / 2 := by field_simp
      _ ≤ c * T := by nlinarith
  have hl : 0 ≤ Real.log (2 + T) ^ 8 := by positivity
  calc E * T * Real.log (2 + T) ^ 8 = T * (E * Real.log (2 + T) ^ 8) := by ring
    _ ≤ T * ((|E| + 1) * Real.log (2 + T) ^ 8) := by gcongr
    _ ≤ T * (c * T) := by gcongr
    _ = _ := by ring

/-- The first moment of the score at a later age, from E:power-saving. -/
def FluctBound (U γ Z : ℝ) : Prop :=
  ∀ (S : Type u) [MeasurableSpace S] (X : Diagram S) (s : ℝ), 1 ≤ s → ∀ v : ℝ, |v| ≤ U →
    X.fluct s v ≤ Z * s ^ (1 / 2 - γ)

lemma fluct_of_saving (hs : UniformSaving.{u}) :
    ∃ U γ Z : ℝ, 0 < U ∧ 0 < γ ∧ γ < 1 / 2 ∧ 0 < Z ∧ FluctBound.{u} U γ Z := by
  obtain ⟨U, γ, C, hU, hγ, hγ1, hC, h⟩ := hs
  refine ⟨U, γ, 2 * C, hU, hγ, hγ1, by positivity, fun S _ X s h1 v hv => ?_⟩
  obtain ⟨m, b⟩ := h S X s h1 v hv 0
  exact (fluct_of_norm X m b).trans_eq (by ring)

/-- **E:power-velocity-width**, with constants common to all fractions. B is the envelope at the
age T and h is the slope of the horizon. The step h is admissible at the allowance B, it is at
least c/(B log(2+T)^8), and B is at most C T^θ (1 + D_t(v)) at every later age t. -/
theorem horizon_width {a cap γ₀ θ U γ Z : ℝ} (hi : UniformAgeInput.{u} a γ₀) (hcap : 0 < cap)
    (hh : UniformHorizons.{u} a cap) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) (hγ : 0 < γ) (hγ1 : γ < 1 / 2)
    (_hZ : 0 < Z) (hf : FluctBound.{u} U γ Z) (hl : UniformLog.{u}) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (S : Type u) [MeasurableSpace S] (X : Diagram S) (v : ℝ),
      |v| ≤ a → |v| ≤ U → ∀ T : ℝ, 2 ≤ T →
        let B := X.envelope v θ T
        let h := X.slope v θ cap T
        1 ≤ B ∧ T * X.curvature v h ≤ B ∧ c / (B * Real.log (2 + T) ^ 8) ≤ h ∧
          ∀ t : ℝ, T ≤ t → B ≤ C * T ^ θ * (1 + X.fluct t v) := by
  obtain ⟨_, C₀, hC₀', hhor⟩ := hh θ hθ
  obtain ⟨hC₀, hhor⟩ := hhor
  obtain ⟨⟨_, _, _, _, _, hsb⟩, _, _, _, _, hsp⟩ := hi
  obtain ⟨d, s₀, hd, hs₀, hlog⟩ := hl
  set q : ℝ := 1 / γ + 1 with hq
  have hp : 2 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
  set K : ℝ := 2 + 40 * q ^ 8 / d with hKd
  have hq0 : 0 < q := by linarith
  have hK : 2 ≤ K := le_add_of_nonneg_right (by positivity)
  have hKq : 40 * q ^ 8 ≤ d * K := by
    rw [hKd, mul_add, mul_div_cancel₀ _ hd.ne']
    linarith
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((sites_fit (2 * K * C₀ ^ 2 * (1 + Z) ^ 2) hd).and
    (eventually_ge_atTop (max 1 s₀)))
  set T₀ := max 2 T₁ with hT₀
  have hT₀2 : 2 ≤ T₀ := le_max_left _ _
  refine ⟨C₀, min (1 / (C₀ * K)) (min cap (1 / T₀)), hC₀, by positivity,
    fun S _ X v hv hvU T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hx := (hsb S X).2.2
  have hy := (hsp S X).2.1
  obtain ⟨hlow, hup, -, -, hcom⟩ := (hhor S X v hv).1 T hT1
  set B := X.envelope v θ T with hBd
  set h := X.slope v θ cap T with hhd
  set L := Real.log (2 + T) with hLd
  have hL : 1 ≤ L := one_le_age_log hT
  have hB : 1 ≤ B := (Real.one_le_rpow hT1 hθ.1.le).trans hlow
  have hB0 : 0 < B := by linarith
  have hBL : 1 ≤ B * L ^ 8 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hL)
  refine ⟨hB, (cutoff_greatest hy hcap hT0 hB0 v).1.2, ?_, fun t ht => (hcom t ht).1⟩
  rcases le_total T T₀ with hsm | hbig
  · -- bounded ages
    refine le_trans ?_ (cutoff_lower hy hcap hT0 hB0 v)
    refine (div_le_self (by positivity) hBL).trans ((min_le_right _ _).trans ?_)
    refine min_le_min le_rfl ?_
    exact (one_div_le_one_div_of_le hT0 hsm).trans (by gcongr)
  · -- large ages
    obtain ⟨hfit, hTm⟩ := hT₁ T ((le_max_right _ _).trans hbig)
    set s := T ^ (1 / γ) with hsd
    have hTs : T ≤ s := Real.self_le_rpow_of_one_le hT1 (by linarith)
    have hs1 : 1 ≤ s := hT1.trans hTs
    set n := ⌈K * B ^ 2 * L ^ 8⌉₊ with hnd
    have hP : 1 ≤ B ^ 2 * L ^ 8 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ hL)
    have hn : K * B ^ 2 * L ^ 8 ≤ n := Nat.le_ceil _
    have hn2 : 2 ≤ K * B ^ 2 * L ^ 8 := by nlinarith
    have hn' : (n : ℝ) ≤ 2 * K * B ^ 2 * L ^ 8 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ K * B ^ 2 * L ^ 8 by linarith)).le
      linarith
    have h2n : 2 ≤ n := by exact_mod_cast hn2.trans hn
    have hD : 1 + X.fluct s v ≤ (1 + Z) * s ^ (1 / 2 - γ) := by
      have h1 := hf S X s hs1 v hvU
      have h2 : 1 ≤ s ^ (1 / 2 - γ) := Real.one_le_rpow hs1 (by linarith)
      linarith
    have hB2 : B ^ 2 ≤ C₀ ^ 2 * T := by
      calc B ^ 2 ≤ (C₀ * √T) ^ 2 := pow_le_pow_left₀ hB0.le hup 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt hT0.le]
    have hsq : T ^ 2 * (s ^ (1 / 2 - γ)) ^ 2 = s := by
      have e : T = s ^ γ := by
        rw [hsd, ← Real.rpow_mul hT0.le, one_div_mul_cancel hγ.ne', Real.rpow_one]
      have hs0 : 0 < s := by linarith
      nth_rewrite 1 [e]
      rw [← mul_pow, ← Real.rpow_add hs0, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
      norm_num
    have hrange : (n : ℝ) * (1 + X.fluct s v) ^ 2 ≤ d * s := by
      have h0 := X.fluct_nonneg s v
      calc (n : ℝ) * (1 + X.fluct s v) ^ 2
          ≤ (2 * K * (C₀ ^ 2 * T) * L ^ 8) * ((1 + Z) * s ^ (1 / 2 - γ)) ^ 2 := by
            refine mul_le_mul (hn'.trans ?_) (pow_le_pow_left₀ (by linarith) hD 2)
              (by positivity) (by positivity)
            gcongr
        _ = (2 * K * C₀ ^ 2 * (1 + Z) ^ 2 * T * L ^ 8) * (s ^ (1 / 2 - γ)) ^ 2 := by ring
        _ ≤ (d * T ^ 2) * (s ^ (1 / 2 - γ)) ^ 2 := by gcongr
        _ = d * s := by rw [mul_assoc, hsq]
    have hgain := (hlog S X s v ((le_max_right _ _).trans (hTm.trans hTs))).2 n h2n hrange
    have hM : 0 < Real.log (2 + s) := Real.log_pos (by linarith)
    have hgq : 1 / Real.log (2 + s) ^ 4 ≤ logGain X.α s :=
      le_add_of_nonneg_left (div_nonneg X.pos.le hM.le)
    have hn1 : (0:ℝ) ≤ (n:ℝ) - 1 := by linarith
    have hJ : 4 * B ≤ Mix.spread X s v n := spread_large hB hL hM
      (log_later hT (by linarith)) (q := q)
      (integral_nonneg fun _ => abs_nonneg _) hd hK hKq hn
      (le_trans (by gcongr) hgain)
    have hstep := spread_le X s T v n
    rw [← spread_same] at hstep
    have hflu : 1 + X.fluct T v ≤ B := by
      simpa [div_self hT0.ne'] using le_envelope (θ := θ) hx hv (right_mem_Icc.mpr hT1)
    have hdist := mul_le_mul_of_nonneg_left (hcom s hTs).2 (Nat.cast_nonneg (α := ℝ) n)
    have hpos : 0 < h := cutoff_pos hy hcap hT0 hB0 v
    have h2B : 2 * B ≤ (2 * K * B ^ 2 * L ^ 8) * (C₀ * h) := by
      have : (n:ℝ) * (C₀ * h) ≤ (2 * K * B ^ 2 * L ^ 8) * (C₀ * h) := by gcongr
      linarith
    have hfin : 1 ≤ (C₀ * K) * (h * (B * L ^ 8)) := by
      refine le_of_mul_le_mul_left ?_ (show 0 < 2 * B by linarith)
      linarith
    rw [div_le_iff₀ (by positivity)]
    refine (min_le_left _ _).trans ?_
    rwa [div_le_iff₀' (by positivity)]

end TetrominoDeposition.Mix.PowerVelocity

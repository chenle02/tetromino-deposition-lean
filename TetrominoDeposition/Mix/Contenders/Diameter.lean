/-
Le Chen. L:mix-a52: contenders on two scales, with constants common to
all fractions. The power case, the cut at a fixed ratio M, and the diameter for a fixed M,
from the master estimate. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Spread.Master
import TetrominoDeposition.Shells.Diameter.ControlScale
import TetrominoDeposition.Shells.Diameter.SeeWide
import TetrominoDeposition.Shells.Diameter.SpecializeWide
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Function Filter

namespace TetrominoDeposition.Mix.Contenders

open Ages (Diagram)
open Cell (AxisZ)
open Shells Shells.Diameter
open Spread

universe v

lemma uniform_mono {R : Type} [MeasurableSpace R] {μ : Measure AxisZ} {c c' : ℝ}
    {E : R → AxisZ → Prop} (h : Uniform μ c E) (hc : c ≤ c') : Uniform μ c' E := by
  obtain ⟨A, h1, h2, h3, h4⟩ := h
  exact ⟨A, h1, h2, fun r => (h3 r).trans hc, fun ν hν => (h4 ν hν).trans hc⟩

/-- Powers of log (2T) are small against any power of T. -/
lemma log_power (C : ℝ) {e : ℝ} (he : 0 < e) (n : ℕ) :
    ∀ᶠ T : ℝ in atTop, C * Real.log (2 * T) ^ n ≤ T ^ e := by
  filter_upwards [eventually_ge_atTop 1, control_scale le_rfl le_rfl le_rfl (le_max_left 1 C) he n]
    with T hT h
  have h1 : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have h2 : Real.log (2 * T) ≤ (1 + 1) * Real.log T + Real.log (2 + T) +
      Real.log (2 + T ^ (1:ℝ) + 1) := by
    have h3 : Real.log (2 * T) ≤ Real.log ((2 + T) * (2 + T ^ (1:ℝ) + 1)) := by
      rw [Real.rpow_one]
      exact Real.log_le_log (by linarith) (by nlinarith)
    have h4 : (2 + T : ℝ) ≠ 0 := by linarith
    have h5 : (2 + T ^ (1:ℝ) + 1 : ℝ) ≠ 0 := by rw [Real.rpow_one]; linarith
    rw [Real.log_mul h4 h5] at h3
    linarith [Real.log_nonneg hT]
  refine (mul_le_mul_of_nonneg_right (le_max_right 1 C) (pow_nonneg h1 n)).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 n)
      (zero_le_one.trans (le_max_left 1 C))).trans h)

lemma room_pos (c : Common) {d : ℝ} (hd : d ∈ Ioo (0:ℝ) (min c.E.a (1/4))) :
    0 < room c.E d :=
  lt_min (half_pos (power_pos c.phys hd).2.2.2.1) one_half_pos

/-- For a fixed radius all conditions on the size hold from some size on. -/
lemma fixed_size (c : Common) {d : ℝ} (hd : d ∈ Ioo (0:ℝ) (min c.E.a (1/4))) (H : ℝ) :
    ∀ᶠ M : ℝ in atTop, c.Big 1 d M ∧ 2 * H ≤ M ^ (1:ℝ) ∧
      c.B * (1 + 2 * H) ^ c.g ≤ M ^ room c.E d := by
  filter_upwards [c.big_eventually le_rfl hd,
    (tendsto_rpow_atTop one_pos).eventually (eventually_ge_atTop (2 * H)),
    (tendsto_rpow_atTop (room_pos c hd)).eventually
      (eventually_ge_atTop (c.B * (1 + 2 * H) ^ c.g))] with M h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- An exponent d for which all exponents of the lemma are positive. -/
lemma exists_d (c : Common) : ∃ d, d ∈ Ioo (0:ℝ) (min c.E.a (1/4)) := by
  have h : 0 < min c.E.a (1/4) := lt_min c.phys.a_pos (by norm_num)
  exact ⟨_, half_pos h, half_lt_self h⟩

section Fixed

variable {c : Common} (hc : ∀ J d M H : ℝ, 1 ≤ J → d ∈ Ioo (0:ℝ) (min c.E.a (1/4)) →
  c.Big J d M → 1 ≤ H → 2 * H ≤ M ^ J → c.B * (1 + 2 * H) ^ c.g ≤ M ^ room c.E d →
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), Bounds c J d M H X)
include hc

/-- **The cut at a fixed ratio.** -/
theorem pair_cut : UniformPairCut.{v} := by
  refine ⟨min c.E.a (1/4), lt_min c.phys.a_pos (by norm_num), min_le_right _ _, fun d hd => ?_⟩
  obtain ⟨hm, hle⟩ := mesh_pos c.phys hd
  refine ⟨meshExponent c.E d, hm, fun K hK => ?_⟩
  obtain ⟨M₀, h₀⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (fixed_size c hd K))
  refine ⟨c.factor, max 1 M₀, c.factor_ge, le_max_left _ _, fun M hM => ?_⟩
  obtain ⟨b1, b2, b3⟩ := h₀ M ((le_max_right _ _).trans hM)
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast (le_max_left _ _).trans hM
  have hM0 : (0:ℝ) < M := one_pos.trans_le hM1
  refine ⟨max 1 (max c.t₁ M * M), le_max_left _ _, ?_⟩
  intro S _ X T A As a hT hA hAs m ends hfit
  have hs := (le_div_iff₀ hM0).2 ((le_max_right _ _).trans hT)
  have e : T / M * M = T := div_mul_cancel₀ _ hM0.ne'
  have key := hc 1 d M K le_rfl hd b1 hK b2 b3 S X (T / M) A As ((le_max_left _ _).trans hs)
    ((le_max_right _ _).trans hs) (by rwa [e]) hAs a m (.pairs ends) hfit
  rw [e] at key
  obtain ⟨k1, -, k3⟩ := key
  exact ⟨k1, fun b hb hl => uniform_mono (k3 b hb hl) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hM1 (neg_le_neg hle)) (zero_le_one.trans c.factor_ge))⟩

/-- **The diameter for a fixed ratio.** -/
theorem wide (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v}) : UniformWide.{v} := by
  intro K ρ δ hK hρ hδ
  obtain ⟨d, hd⟩ := exists_d c
  obtain ⟨hm, -⟩ := mesh_pos c.phys hd
  have hf := one_pos.trans_le c.factor_ge
  have small := tendsto_rpow_neg_atTop hm
  obtain ⟨M₀, h₀⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((fixed_size c hd K).and ((small.eventually (Iic_mem_nhds hρ)).and
      (small.eventually (Iic_mem_nhds (div_pos hδ hf))))))
  obtain ⟨_, _, s₀, _, _, hs₀, hS⟩ := HS
  obtain ⟨_, _, _, s₁, _, _, _, _, _, hP⟩ := HP
  refine ⟨max 1 M₀, le_max_left _ _, fun M hM => ?_⟩
  obtain ⟨⟨b1, b2, b3⟩, b4, b5⟩ := h₀ M ((le_max_right _ _).trans hM)
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast (le_max_left _ _).trans hM
  have hM0 : (0:ℝ) < M := one_pos.trans_le hM1
  refine ⟨max 1 (max (max c.t₁ M) (max s₀ s₁) * M), le_max_left _ _, ?_⟩
  intro S _ X t A ht hA a y m ends hends
  have hs := (le_div_iff₀ hM0).2 ((le_max_right _ _).trans ht)
  obtain ⟨g1, g2⟩ := max_le_iff.1 hs
  obtain ⟨g3, g4⟩ := max_le_iff.1 g1
  obtain ⟨g5, g6⟩ := max_le_iff.1 g2
  have hsp : 0 < t / M := one_pos.trans_le (hs₀.trans g5)
  have ht0 : 0 < t := one_pos.trans_le ((le_max_left _ _).trans ht)
  have e : t / M * M = t := div_mul_cancel₀ _ hM0.ne'
  obtain ⟨As, hAs, -⟩ := (hS S X (t / M) g5).1
  have hAs0 : 0 < As := one_pos.trans_le hAs.1
  have fit : (moved y (.pairs ends)).fits ((M:ℝ) ^ (1:ℝ) * A ^ 2) (K * A ^ 2) := by
    intro i
    obtain ⟨h1, h2⟩ := hends i
    change |(((ends i).1 - y : ℤ) : ℝ)| ≤ _ ∧ |(((ends i).2 - y : ℤ) : ℝ)| ≤ _
    rw [Int.cast_sub, Int.cast_sub]
    exact ⟨h1, h2⟩
  have key := (hc 1 d M K le_rfl hd b1 hK b2 b3 S X (t / M) A As g3 g4 (by rwa [e]) hAs
    (a + 0) m _ fit).2.1
  rw [e] at key
  have slack : (M:ℝ) ^ (-(1:ℝ)/2) * (A / X.d) ≤ As / X.d := by
    have h1 := (hP S X (t / M) t As A g6 (div_le_self ht0.le hM1) hAs hA).2.2
    rw [div_div_cancel₀ ht0.ne', div_le_iff₀ hAs0, Real.sqrt_eq_rpow] at h1
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (d_pos X).le
    rw [neg_div, Real.rpow_neg hM0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hM0 _)]
    exact h1
  refine uniform_shift X (s := 0) (d := y) (wide_joint _ _ _ _ _) hδ.le (fun r Y Y' h h' => ?_)
    (uniform_mono key ?_)
  · exact specialize_wide slack (mul_le_mul_of_nonneg_right b4 (sq_nonneg _)) (carry_wide h h')
  · have := (le_div_iff₀ hf).1 b5
    rwa [mul_comm]

/-- **The power case.** -/
theorem wide_diameter : UniformWideDiameter.{v} := by
  intro κ hκ
  obtain ⟨d, hd⟩ := exists_d c
  obtain ⟨hm, -⟩ := mesh_pos c.phys hd
  refine ⟨κ * meshExponent c.E d, mul_pos hκ.1 hm, fun p k hp => ?_⟩
  have hκ0 := hκ.1
  have hJ : 1 ≤ p / κ + 1 := le_add_of_nonneg_left (div_nonneg (zero_le_one.trans hp) hκ0.le)
  have hr := room_pos c hd
  have big := tendsto_rpow_atTop hκ0
  obtain ⟨T₀, h₀⟩ := eventually_atTop.1 (((eventually_ge_atTop (3:ℝ)).and
    ((big.eventually (c.big_eventually hJ hd)).and (big.eventually (eventually_ge_atTop c.t₁)))).and
    ((log_power 2 (mul_pos hκ0 (one_pos.trans_le hJ)) k).and
      (log_power (c.B * 3 ^ c.g) (mul_pos hκ0 hr) (k * c.g))))
  refine ⟨c.factor, max 1 T₀, c.factor_ge, le_max_left _ _, ?_⟩
  intro S _ X T A As a hT hA hAs m l hfit
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h₀ T ((le_max_right _ _).trans hT)
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hlog : 1 ≤ Real.log (2 * T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans (show (3:ℝ) ≤ 2 * T by linarith)
  have hH : 1 ≤ Real.log (2 * T) ^ k := one_le_pow₀ hlog
  have e : T ^ (1 - κ) * T ^ κ = T := by
    rw [← Real.rpow_add hT0, sub_add_cancel, Real.rpow_one]
  have hMs : T ^ κ ≤ T ^ (1 - κ) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [hκ.2])
  have hA1 : 1 ≤ A ^ 2 := one_le_pow₀ hA.1
  have radius : c.B * (1 + 2 * Real.log (2 * T) ^ k) ^ c.g ≤ (T ^ κ) ^ room c.E d := by
    rw [← Real.rpow_mul hT0.le]
    refine le_trans ?_ h5
    rw [mul_assoc, pow_mul, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _)
      (zero_le_one.trans c.B_ge)
  have fit : l.fits ((T ^ κ) ^ (p / κ + 1) * A ^ 2) (Real.log (2 * T) ^ k * A ^ 2) := by
    cases l with
    | pairs ends => exact hfit
    | free site =>
      intro i
      refine (hfit i).trans ?_
      rw [← Real.rpow_mul hT0.le, mul_add, mul_div_cancel₀ _ hκ0.ne', mul_one,
        Real.rpow_add hT0, mul_assoc]
      exact le_mul_of_one_le_right (Real.rpow_nonneg hT0.le _)
        (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hT1 hκ0.le) hA1)
  have key := hc _ d (T ^ κ) _ hJ hd h2 hH (by rwa [← Real.rpow_mul hT0.le]) radius S X
    (T ^ (1 - κ)) A As (h3.trans hMs) hMs (by rwa [e]) hAs a m l fit
  rw [e, ← Real.rpow_mul hT0.le, mul_neg] at key
  exact ⟨key.1, key.2.1⟩

end Fixed

/-- **L:mix-a52.** -/
theorem contenderSupply : ContenderSupply.{v} := by
  intro HS HP HO HQ HG
  obtain ⟨c, hc⟩ := master HS HP HO HQ HG
  exact ⟨wide_diameter hc, pair_cut hc, wide hc HS HP⟩

end TetrominoDeposition.Mix.Contenders

/-
Le Chen. The mass on a rare event, and powers of the logarithm. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.TimesCrude
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Asymptotics

namespace TetrominoDeposition.Exchange

variable {Ω : Type*} [MeasurableSpace Ω]

lemma log_large : Tendsto (fun n : ℕ => Real.log (2+n)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)

lemma log_power (q : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    Real.log (2+n) ^ q ≤ C * (n : ℝ) ^ ε := by
  refine ⟨3 ^ ε, by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => (2 : ℝ) + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h := ((isLittleO_log_rpow_rpow_atTop q hε).comp_tendsto ht).bound one_pos
  filter_upwards [h, eventually_ge_atTop 1] with n hn h1
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have hl : 0 ≤ Real.log (2+n) := Real.log_nonneg (by linarith)
  simp only [Function.comp, one_mul, Real.norm_eq_abs] at hn
  rw [abs_of_nonneg (Real.rpow_nonneg hl _), abs_of_nonneg (by positivity)] at hn
  refine hn.trans ?_
  rw [← Real.mul_rpow (by norm_num) (by linarith)]
  exact Real.rpow_le_rpow (by positivity) (by linarith) hε.le

/-- Powers of the pointwise bound on the good event. -/
lemma cap_power {b p ε : ℝ} (hb : 0 < b) (hp : 0 < p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (16 * (4 + Real.log (2+n) ^ b) ^ 2 + 2) ^ p ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, h⟩ := log_power (b*2*p) hε
  refine ⟨402 ^ p * C, by positivity, ?_⟩
  filter_upwards [h, log_large.eventually_ge_atTop 1] with n hn hl
  have hl0 : 0 ≤ Real.log (2+n) := by linarith
  have hR : 1 ≤ Real.log (2+n) ^ b := Real.one_le_rpow hl hb.le
  have h2 : 16 * (4 + Real.log (2+n) ^ b) ^ 2 + 2 ≤ 402 * (Real.log (2+n) ^ b) ^ 2 := by
    nlinarith
  calc _ ≤ (402 * (Real.log (2+n) ^ b) ^ 2) ^ p := by
        exact Real.rpow_le_rpow (by positivity) h2 hp.le
    _ = 402 ^ p * Real.log (2+n) ^ (b*2*p) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hl0, ← Real.rpow_mul hl0]
        norm_num
    _ ≤ _ := (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (by ring)

/-- A function vanishing off an event costs at most its bound on the event. -/
lemma zero_off (P : Measure Ω) {T U : Ω → ENNReal} {E : Set Ω} {p : ℝ} (hp : 0 < p)
    (hle : ∀ ω, T ω ≤ U ω) (h0 : ∀ ω, ω ∉ E → T ω = 0) :
    ∫⁻ ω, T ω ^ p ∂P ≤ ∫⁻ ω in toMeasurable P E, U ω ^ p ∂P := by
  rw [← lintegral_indicator (measurableSet_toMeasurable P E)]
  refine lintegral_mono fun ω => ?_
  by_cases h : ω ∈ toMeasurable P E
  · rw [indicator_of_mem h]
    exact ENNReal.rpow_le_rpow (hle ω) hp.le
  · rw [h0 ω fun he => h (subset_toMeasurable P E he), ENNReal.zero_rpow_of_pos hp]
    exact zero_le

namespace Family

variable {F : Family Ω} {P : Measure Ω}

lemma horizon_power (n : ℕ) (q : ℝ) : F.N n ^ q = (n : ℝ) ^ ((1+F.ζ)*q) :=
  (Real.rpow_mul (Nat.cast_nonneg n) _ _).symm

/-- Events of probability O(n^(-J')) have T_N^p mass O(n^(-J)), J' = 2J+8p(1+ζ). -/
lemma rare_mass [IsProbabilityMeasure P] (h1 : F.α ≤ 1) (hζ : 0 < F.ζ)
    (hR : ∀ n l, (F.sample n l).Regular) (hT : F.SizeTails P) (hC : F.PriceCap P)
    {p : ℝ} (hp : 1 ≤ p) (J : ℝ) {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧
    F.Uniformly fun n s => ∀ E : Set Ω,
      P E ≤ ENNReal.ofReal (A * (n : ℝ) ^ (-(2*J+8*p*(1+F.ζ)))) →
      ∫⁻ ω in E, s.mass (F.ν n) univ ω ^ p ∂P ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-J)) := by
  obtain ⟨B, hB, h⟩ := crude_moment h1 hζ hR hT hC (p := 2*p) (by linarith)
  refine ⟨(A*B) ^ (1/2 : ℝ), by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n h hn l hl E hE
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM := h l hl
  rw [horizon_power] at hM
  have := event_power P E ((hR n l).mass_meas F.α (F.N n) univ) hn' hA.le hB.le hE hM
  refine this.trans (le_of_eq ?_)
  congr 3
  ring

end Family

end TetrominoDeposition.Exchange

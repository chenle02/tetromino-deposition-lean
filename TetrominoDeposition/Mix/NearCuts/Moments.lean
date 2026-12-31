/-
Le Chen. Moments from the tails of the crude bounds. This replaces the
variable J_* of the book in L:mix-cuts, Step 1: a variable that exceeds K (N+y)^4 with
probability at most 300 exp(-2y), for every y ≥ 0, has moments at most a constant times those
of K N^4. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NearCutsTarget
public import TetrominoDeposition.Exchange.TimesCrude

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Mix.NearCuts

open Exchange

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A variable with these tails is finite almost surely. -/
lemma finite_of_tails {P : Measure Ω} {Z : Ω → ℝ≥0∞} {K N : ℝ}
    (h : ∀ y : ℝ, 0 ≤ y → P {ω | ENNReal.ofReal (K * (N + y) ^ 4) < Z ω} ≤
      ENNReal.ofReal (300 * Real.exp (-2 * y))) : ∀ᵐ ω ∂P, Z ω ≠ ∞ := by
  have ht : Tendsto (fun y : ℝ => ENNReal.ofReal (300 * Real.exp (-2 * y))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => 300 * Real.exp (-2 * y)) atTop (𝓝 (300 * 0)) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0))).const_mul 300
    have h2 := ENNReal.tendsto_ofReal h1
    simpa using h2
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto ht ?_) zero_le
  filter_upwards [eventually_ge_atTop 0] with y hy
  refine (measure_mono fun ω hω => ?_).trans (h y hy)
  have : Z ω = ∞ := not_not.1 hω
  simp only [mem_ofPred_eq,this,ENNReal.ofReal_lt_top]

/-- All moments from the tails. The constant depends on the order alone. -/
lemma moment_of_tails {q : ℝ} (hq : 1 ≤ q) : ∃ B : ℝ, 0 < B ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ≥0∞)
      (K N : ℝ), Measurable Z → 0 < K → 1 ≤ N →
      (∀ y : ℝ, 0 ≤ y → P {ω | ENNReal.ofReal (K * (N + y) ^ 4) < Z ω} ≤
        ENNReal.ofReal (300 * Real.exp (-2 * y))) →
      ∫⁻ ω, Z ω ^ q ∂P ≤ ENNReal.ofReal (B * (K ^ q * N ^ (4 * q))) := by
  have hq0 : 0 < q := by linarith
  have h4 : 1 ≤ 4 * q := by linarith
  obtain ⟨M,hM,hE⟩ := excess_moment (c := 2) (C := 300) two_pos h4
  refine ⟨2 ^ (4*q-1) * (1 + M),by positivity,?_⟩
  intro Ω _ P _ Z K N hZ hK hN h
  have hN0 : 0 < N := by linarith
  let V : Ω → ℝ := fun ω => ((Z ω).toReal / K) ^ (1/4 : ℝ)
  have hV0 (ω) : 0 ≤ V ω := by positivity
  have hVm : Measurable V := (hZ.ennreal_toReal.div_const K).pow_const _
  have hV4 (ω) : K * V ω ^ (4:ℕ) = (Z ω).toReal := by
    have : V ω ^ (4:ℕ) = (Z ω).toReal / K := by
      simp only [V]
      rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
      norm_num
    rw [this]
    field_simp
  have hY := hE P V N hVm fun y hy => by
    refine (measure_mono fun ω hω => ?_).trans (h y hy)
    have h1 : N + y < V ω := hω
    have h2 : K * (N + y) ^ 4 < (Z ω).toReal := by
      rw [← hV4]
      gcongr
    have h3 : Z ω ≠ ∞ := fun e => by
      rw [e,ENNReal.toReal_top] at h2
      have : 0 < K * (N + y) ^ 4 := by positivity
      linarith
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) h3).2 h2
  let Y : Ω → ℝ := fun ω => max (V ω - N) 0
  have hpoint : ∀ᵐ ω ∂P, Z ω ^ q ≤ ENNReal.ofReal (K ^ q * 2 ^ (4*q-1)) *
      (ENNReal.ofReal (N ^ (4*q)) + ENNReal.ofReal (Y ω ^ (4*q))) := by
    filter_upwards [finite_of_tails h] with ω hω
    have hY0 : 0 ≤ Y ω := le_max_right _ _
    have hle : V ω ≤ N + Y ω := by linarith [le_max_left (V ω - N) 0]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_toReal hω,ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hV4,Real.mul_rpow hK.le (by positivity),← Real.rpow_natCast,← Real.rpow_mul (hV0 ω)]
    push_cast
    rw [mul_assoc]
    gcongr
    exact (Real.rpow_le_rpow (hV0 ω) hle (by linarith)).trans (power_sum hN0.le hY0 h4)
  have hNq : 1 ≤ N ^ (4*q) := Real.one_le_rpow hN (by linarith)
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (K ^ q * 2 ^ (4*q-1)) *
        (ENNReal.ofReal (N ^ (4*q)) + ENNReal.ofReal (Y ω ^ (4*q))) ∂P := lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (K ^ q * 2 ^ (4*q-1)) *
        (ENNReal.ofReal (N ^ (4*q)) + ∫⁻ ω, ENNReal.ofReal (Y ω ^ (4*q)) ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    _ ≤ ENNReal.ofReal (K ^ q * 2 ^ (4*q-1)) *
        (ENNReal.ofReal (N ^ (4*q)) + ENNReal.ofReal M) := by gcongr
    _ = ENNReal.ofReal (K ^ q * 2 ^ (4*q-1) * (N ^ (4*q) + M)) := by
        rw [← ENNReal.ofReal_add (by positivity) hM.le,← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ K ^ q * 2 ^ (4*q-1) * ((1 + M) * N ^ (4*q)) := by gcongr; nlinarith
          _ = _ := by ring

/-- The norm from the moment. -/
lemma lpSize_le {P : Measure Ω} {p c : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c) {Z : Ω → ℝ≥0∞}
    (h : ∫⁻ ω, Z ω ^ p ∂P ≤ ENNReal.ofReal (c ^ p)) : lpSize P p Z ≤ ENNReal.ofReal c := by
  have hp0 : 0 < p := by linarith
  unfold lpSize
  calc _ ≤ ENNReal.ofReal (c ^ p) ^ (1/p) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),← Real.rpow_mul hc,
        mul_one_div_cancel hp0.ne',Real.rpow_one]

/-- The moment from the norm. -/
lemma moment_le {P : Measure Ω} {p c : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c) {Z : Ω → ℝ≥0∞}
    (h : lpSize P p Z ≤ ENNReal.ofReal c) : ∫⁻ ω, Z ω ^ p ∂P ≤ ENNReal.ofReal (c ^ p) := by
  have hp0 : 0 < p := by linarith
  have h1 : lpSize P p Z ^ p ≤ ENNReal.ofReal c ^ p := by gcongr
  rwa [lpSize,← ENNReal.rpow_mul,one_div_mul_cancel hp0.ne',ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hc hp0.le] at h1

end TetrominoDeposition.Mix.NearCuts

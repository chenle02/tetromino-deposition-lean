/-
Le Chen. Proof of L:mix-a40 from L:mix-tilt. The duration M r is written
as N blocks of m - ⌈η m⌉ intervals of a length r' in [r, 2r]. The sites are covered by cells,
each cell pays Markov's bound, and half of the decay absorbs the number of cells. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.TiltedSupplyTarget
import TetrominoDeposition.Speed.StrictClauses
import TetrominoDeposition.Speed.StrictSpeedClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix.TiltedBound

open Graphical (Counts Marks)
open Ages (Diagram)

/-- Every site within w x of z lies within w/2 of one of the 2n+1 points z + i w, x ≤ n. -/
theorem near_cell {w z y x : ℝ} {n : ℕ} (hw : 0 < w) (hx : x ≤ n) (hy : |y - z| ≤ w * x) :
    ∃ i ∈ Finset.Icc (-(n:ℤ)) n, |y - (z + i * w)| ≤ w / 2 := by
  have hr := abs_sub_round ((y - z) / w)
  have h₁ : |(y - z) / w| ≤ n := by
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
    nlinarith
  rw [abs_le] at hr h₁
  refine ⟨round ((y - z) / w), Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · have : (-(n:ℝ)) - 1 < (round ((y - z) / w) : ℝ) := by linarith
    have : (-(n:ℤ)) - 1 < round ((y - z) / w) := by exact_mod_cast this
    omega
  · have : (round ((y - z) / w) : ℝ) < n + 1 := by linarith
    have : round ((y - z) / w) < (n:ℤ) + 1 := by exact_mod_cast this
    omega
  · have : y - (z + (round ((y - z) / w) : ℝ) * w) =
        ((y - z) / w - round ((y - z) / w)) * w := by field_simp; ring
    rw [this, abs_mul, abs_of_pos hw]
    have := abs_sub_round ((y - z) / w)
    nlinarith

/-- The exponent of one cell. Here h is the share given up. -/
theorem block_rate {η h k a ε : ℝ} (hη : η ≤ 1 / 4) (hh : h ≤ 5 / 4 * η)
    (hε : 0 < ε) (hk : 0 ≤ k) (ha : 0 ≤ k - a) (hs : η * k ≤ ε / 64) :
    a + ε / 2 ≤ (1 - h) * (k + 2 * ε) - ε / 4 := by
  have h₁ : h * k ≤ 5 / 4 * (η * k) := by nlinarith
  have h₂ : h * ε ≤ 5 / 16 * ε := by nlinarith
  nlinarith

/-- The share given up is at most 5/4 η, since 4/η ≤ m. -/
theorem share_le {η : ℝ} {m : ℕ} (h₀ : 0 < η) (hm : 4 / η ≤ m) :
    (⌈η * m⌉₊ : ℝ) / m ≤ 5 / 4 * η := by
  have h4 : 4 ≤ (m:ℝ) * η := (div_le_iff₀ h₀).1 hm
  have hp : 0 < (m:ℝ) := (by positivity : (0:ℝ) < 4 / η).trans_le hm
  have hc := Nat.ceil_lt_add_one (show 0 ≤ η * (m:ℝ) by positivity)
  rw [div_le_iff₀ hp]
  nlinarith

/-- Markov's bound for the event that a variable F exceeds N (b + δ) on the scale s. -/
theorem exceed {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {F : S → ℝ} {H s b δ T : ℝ} {N : ℕ} (hH : 0 < H) (hs : 0 < s)
    (hi : Integrable (fun ω => Real.exp (H * F ω / s)) μ)
    (hb : ∫ ω, Real.exp (H * F ω / s) ∂μ ≤ Real.exp (H * N * b))
    (hT : N * (b + δ) * s ≤ T) :
    μ.real {ω | T < F ω} ≤ Real.exp (-(H * N * δ)) := by
  have he : (fun ω => Real.exp (H * F ω / s)) = fun ω => Real.exp (H / s * F ω) := by
    funext ω; congr 1; ring
  rw [he] at hi hb
  have h := measure_ge_le_exp_mul_mgf (μ := μ) (X := F) T (t := H / s) (by positivity) hi
  have h₀ : μ.real {ω | T < F ω} ≤ μ.real {ω | T ≤ F ω} :=
    measureReal_mono fun ω (hω : T < F ω) => hω.le
  refine (h₀.trans h).trans ?_
  calc Real.exp (-(H / s) * T) * mgf F μ (H / s)
      ≤ Real.exp (-(H / s) * T) * Real.exp (H * N * b) := by
        gcongr; exact hb
    _ = Real.exp (H * N * b - H / s * T) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(H * N * δ)) := by
        apply Real.exp_le_exp.2
        have : H / s * (N * (b + δ) * s) ≤ H / s * T := by gcongr
        have e : H / s * (N * (b + δ) * s) = H * N * (b + δ) := by field_simp
        rw [e] at this
        linarith

/-- The speed is least at the slope 0. -/
theorem speed_min {S : Type*} [MeasurableSpace S] (X : Diagram S) (l : ℝ) :
    X.speed 0 ≤ X.speed l := by
  rcases lt_trichotomy l 0 with h | rfl | h
  · rw [← Speed.speed_even X l]
    exact (Speed.speed_gain X (neg_pos.2 h)).le
  · exact le_rfl
  · exact (Speed.speed_gain X h).le

/-- A duration M r with M ≥ L is N blocks of L intervals of a length r' in [r, 2r]. -/
theorem exists_blocks {L M r : ℝ} (hL0 : 0 < L) (hML : L ≤ M) (hr0 : 0 < r) :
    ∃ (N : ℕ) (r' : ℝ), 1 ≤ N ∧ N * L ≤ M ∧ M ≤ 2 * (N * L) ∧ N * L * r' = M * r ∧
      r ≤ r' ∧ r' ≤ 2 * r := by
  have hM0 : 0 < M := hL0.trans_le hML
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊M / L⌋₊ := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by
    rw [hN]; exact Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hL0]; linarith)
  have hN1' : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hNL : N * L ≤ M := by
    rw [← le_div_iff₀ hL0, hN]; exact Nat.floor_le (by positivity)
  have hNL2 : M ≤ 2 * (N * L) := by
    have h₁ : M / L < N + 1 := by rw [hN]; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hL0] at h₁
    nlinarith
  have hNL0 : 0 < N * L := by positivity
  refine ⟨N, M * r / (N * L), hN1, hNL, hNL2, by field_simp, ?_, ?_⟩
  · rw [le_div_iff₀ hNL0]; nlinarith
  · rw [div_le_iff₀ hNL0]; nlinarith

/-- The two scales of ages r ≤ r' ≤ 2r. -/
theorem scales_near {r r' A B R a b : ℝ} (ha : 0 < a) (hR : 0 < R) (hr0 : 0 < r) (hA0 : 0 < A)
    (hrr : r ≤ r') (hrr2 : r' ≤ 2 * r)
    (hw : (r' / r) ^ a / R ≤ B / A ∧ B / A ≤ R * (r' / r) ^ b ∧ B / A ≤ Real.sqrt (r' / r)) :
    A ≤ R * B ∧ B ≤ 2 * A := by
  constructor
  · have h₁ : 1 ≤ (r' / r) ^ a := Real.one_le_rpow ((one_le_div hr0).2 hrr) ha.le
    have h₂ : 1 / R ≤ B / A := (by gcongr : 1 / R ≤ (r' / r) ^ a / R).trans hw.1
    rw [div_le_div_iff₀ hR hA0] at h₂
    linarith
  · have h₁ : Real.sqrt (r' / r) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ hr0]; linarith
    exact (div_le_iff₀ hA0).1 (hw.2.2.trans h₁)

/-- The union over the cells, whose number is absorbed by half of the decay. -/
theorem union_cells {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {E : Set S} {F : ℤ → S → ℝ} {T c Q M : ℝ} {n : ℕ} (hc0 : 0 < c) (hQ0 : 0 < Q) (hM0 : 0 < M)
    (hn : (n:ℝ) ≤ Q * M + 1)
    (hsub : ∀ᵐ ω ∂μ, ω ∈ E → ∃ i ∈ Finset.Icc (-(n:ℤ)) n, T < F i ω)
    (hone : ∀ i, μ.real {ω | T < F i ω} ≤ Real.exp (-(2 * (c * M)))) :
    μ.real E ≤ (3 + 2 * Q / c) * Real.exp (-(c * M)) := by
  have hcard : (((Finset.Icc (-(n:ℤ)) n).card : ℕ) : ℝ) ≤ 3 + 2 * Q * M := by
    have : (Finset.Icc (-(n:ℤ)) n).card = 2 * n + 1 := by rw [Int.card_Icc]; omega
    rw [this]; push_cast; linarith
  have hsub' : E ≤ᵐ[μ] ⋃ i ∈ Finset.Icc (-(n:ℤ)) n, {ω | T < F i ω} := by
    filter_upwards [hsub] with ω hω hE
    obtain ⟨i, hi, h⟩ := hω hE
    exact mem_iUnion₂.2 ⟨i, hi, h⟩
  calc _ ≤ μ.real (⋃ i ∈ Finset.Icc (-(n:ℤ)) n, {ω | T < F i ω}) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub')
    _ ≤ ∑ i ∈ Finset.Icc (-(n:ℤ)) n, μ.real {ω | T < F i ω} := measureReal_biUnion_finset_le _ _
    _ ≤ (Finset.Icc (-(n:ℤ)) n).card • Real.exp (-(2 * (c * M))) :=
        Finset.sum_le_card_nsmul _ _ _ fun i _ => hone i
    _ ≤ (3 + 2 * Q * M) * Real.exp (-(2 * (c * M))) := by rw [nsmul_eq_mul]; gcongr
    _ ≤ (3 + 2 * Q / c) * Real.exp (c * M) * Real.exp (-(2 * (c * M))) := by
        gcongr
        have h₁ : 1 ≤ Real.exp (c * M) := Real.one_le_exp (by positivity)
        have h₂ : c * M ≤ Real.exp (c * M) := by linarith [Real.add_one_le_exp (c * M)]
        have h₃ : 2 * Q * M = 2 * Q / c * (c * M) := by field_simp
        have h₄ : 2 * Q / c * (c * M) ≤ 2 * Q / c * Real.exp (c * M) := by gcongr
        nlinarith
    _ = (3 + 2 * Q / c) * Real.exp (-(c * M)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **L:mix-a40**, E:mix-51. -/
theorem uniform_bound.{v} (hS : UniformScale.{v}) (hW : UniformPowerRatio.{v})
    (hT : UniformTiltedMean.{v}) : UniformTiltedBound.{v} := by
  intro D P ξ hD hP hξ
  obtain ⟨_, _, s₀, _, _, _, hS⟩ := hS
  obtain ⟨a, _, R, t₀, ha, _, _, hR, ht₀, hW⟩ := hW
  obtain ⟨ε, hε, hε1, hεξ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 16 * ε ≤ ξ :=
    ⟨min 1 (ξ / 16), by positivity, min_le_left _ _, by linarith [min_le_right 1 (ξ / 16)]⟩
  obtain ⟨η, H, m, r₀, hη, hη4, hH, hm1, hηm, _, h⟩ :=
    hT (max 1 (2 * P)) ε (le_max_left _ _) hε hε1
  have hm : (0:ℝ) < m := by exact_mod_cast hm1
  have hsh := share_le hη hηm
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (m:ℝ) - ⌈η * m⌉₊ := ⟨_, rfl⟩
  have hLm : L ≤ m := by rw [hL]; linarith [(Nat.cast_nonneg ⌈η * (m:ℝ)⌉₊ : (0:ℝ) ≤ _)]
  have hLe : (1 - (⌈η * m⌉₊ : ℝ) / m) * m = L := by rw [hL]; field_simp
  have hL0 : 0 < L := by rw [← hLe]; exact mul_pos (by linarith) hm
  have hR0 : 0 < R := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = H * ε / (16 * m) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = D * R ^ 2 / (2 * (η * m)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  refine ⟨c, 3 + 2 * Q / c, m, max (max (r₀ m) s₀) t₀, hc0, by positivity,
    by exact_mod_cast hm1, le_max_of_le_right ht₀, ?_⟩
  intro S _ X M r A u e z hM hr hA hu he
  have hrm : r₀ m ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hrs : s₀ ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hrt : t₀ ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hM0 : 0 < M := by linarith
  -- the number N of blocks and the length r'
  obtain ⟨N, r', hN1, hNL, hNL2, ht, hrr, hrr2⟩ := exists_blocks hL0 (hLm.trans hM) hr0
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN1
  have hr'0 : 0 < r' := hr0.trans_le hrr
  obtain ⟨B, hB⟩ := (hS S X r' (hrs.trans hrr)).1.exists
  have hA0 : 0 < A := by linarith [hA.1]
  have hB0 : 0 < B := by linarith [hB.1]
  obtain ⟨hAB, hBA⟩ := scales_near ha hR0 hr0 hA0 hrr hrr2 (hW S X r r' A B hrt hrr hA hB)
  -- the tilt at the new scale
  have hu' : |u * B / A| ≤ max 1 (2 * P) := by
    refine le_max_of_le_right ?_
    rw [abs_div, abs_mul, abs_of_pos hB0, abs_of_pos hA0, div_le_iff₀ hA0]
    nlinarith [abs_nonneg u]
  have hub : u * B / A / B = u / A := by field_simp
  have key := h S X m r' B (u * B / A) le_rfl (hrm.trans hrr) hB hu'
  dsimp only at key
  rw [hub] at key
  generalize hα : (∫ ω, (X.score 0 (m * r') (u / A) 0 ω - m * r' * X.speed 0) ∂X.law) /
    (m * B) = α at key
  obtain ⟨⟨-, hk₁, -, hk₂⟩, hcell⟩ := key
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = r' * (X.speed (u / A) - X.speed 0) / B := ⟨_, rfl⟩
  rw [← hk] at hk₁ hk₂
  have hk0 : 0 ≤ k := by
    rw [hk]; exact div_nonneg (mul_nonneg hr'0.le (sub_nonneg.2 (speed_min X _))) hB0.le
  have hrate := block_rate hη4 hsh hε hk0 hk₁ hk₂
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = η * m * B ^ 2 := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  choose G hG hF hi hb using fun i : ℤ => hcell N e (z + i * w) hN1 he
  rw [← hL, ht] at hF hi hb
  obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = M * r * (X.speed (u / A) - X.speed 0) + ξ * M * A := ⟨_, rfl⟩
  have hTb : N * (α + ε / 2 + ε / 4) * (m * B) ≤ T := by
    have h₁ : N * (α + ε / 2 + ε / 4) * (m * B) ≤
        N * ((1 - (⌈η * m⌉₊ : ℝ) / m) * (k + 2 * ε)) * (m * B) := by
      gcongr; linarith
    have h₂ : N * ((1 - (⌈η * m⌉₊ : ℝ) / m) * (k + 2 * ε)) * (m * B) =
        N * L * (k * B) + 2 * ε * (N * L) * B := by rw [← hLe]; ring
    have h₃ : N * L * (k * B) = M * r * (X.speed (u / A) - X.speed 0) := by
      rw [← ht, hk]; field_simp
    have h₄ : 2 * ε * (N * L) * B ≤ ξ * M * A := by
      calc 2 * ε * (N * L) * B ≤ 2 * ε * M * (2 * A) := by gcongr
        _ = 4 * ε * (M * A) := by ring
        _ ≤ ξ * (M * A) := by gcongr; linarith
        _ = ξ * M * A := by ring
    rw [hTd]; linarith
  -- the cells
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈Q * M⌉₊ := ⟨_, rfl⟩
  have hn₁ : Q * M ≤ n := by rw [hn]; exact Nat.le_ceil _
  have hn₂ : (n:ℝ) ≤ Q * M + 1 := by
    rw [hn]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hD2 : D * M * A ^ 2 / 2 ≤ w * (Q * M) := by
    have h₁ : w * (Q * M) = D * M * (R * B) ^ 2 / 2 := by rw [hw, hQ]; field_simp
    rw [h₁]; gcongr
  refine union_cells (T := T) (F := fun i ω => G i (Cell.modSlab (X.N ω) (Cell.marks (X.B ω))
    (X.physical e) (X.physical (e + M * r)))) hc0 hQ0 hM0 hn₂ ?_ fun i => ?_
  · filter_upwards [ae_all_iff.2 hF] with ω hω
    rintro ⟨y, hy, hq⟩
    obtain ⟨i, hi, hiy⟩ := near_cell hw0 hn₁ (hy.trans hD2)
    have := hω i y (by rw [← hw]; exact hiy)
    refine ⟨i, hi, lt_of_lt_of_le ?_ this⟩
    rw [hTd]; linarith
  · refine (exceed hH (by positivity) (hi i) (hb i) hTb).trans (Real.exp_le_exp.2 ?_)
    have h₁ : M ≤ 2 * (N * m) := hNL2.trans (by gcongr)
    have h₂ : 2 * (c * M) ≤ 2 * (c * (2 * (N * m))) := by gcongr
    have h₃ : 2 * (c * (2 * (N * m))) = H * N * (ε / 4) := by rw [hc]; field_simp; ring
    linarith

end TetrominoDeposition.Mix.TiltedBound

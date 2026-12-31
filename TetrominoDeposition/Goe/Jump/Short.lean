/-
Le Chen. One short step of duration t^120 for a fixed forward profile: after the average over
the shift the two kernels differ by at most C t^132. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Level
public import TetrominoDeposition.Goe.Jump.Quiet
public import TetrominoDeposition.Goe.Jump.Average

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Goe.Jump

lemma inv_pow_mul {t : ℝ} (ht : 0 < t) {a b : ℕ} (h : a ≤ b) : t⁻¹ ^ a * t ^ b = t ^ (b - a) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht.ne', one_pow,
    one_mul]

/-- The cells of one short step. -/
lemma frame_exists {t : ℝ} (ht : t ∈ Small) : ∃ (w z₀ : ℚ) (n : ℕ), t ^ 72 ≤ w ∧
    (w : ℝ) ≤ 2 * t ^ 72 ∧ (n : ℝ) ≤ 8 * t⁻¹ ^ 73 ∧
      Frame w z₀ t⁻¹ (half t) (8 * t⁻¹ ^ 81 * t ^ 80) (t⁻¹ ^ 120) n := by
  have t0 := ht.1
  have t1 := small_le ht
  have i2 : 2 ≤ t⁻¹ := by
    rw [le_inv_comm₀ two_pos t0]
    simpa using ht.2
  have p0 : 0 < t ^ 72 := by positivity
  have p1 : t ^ 72 ≤ 1 / 4 := (pow_le_pow_of_le_one t0.le t1 (by norm_num : 4 ≤ 72)).trans
    (four_small ht)
  have p2 : t ^ 72 ≤ 1 / 64 := by
    calc t ^ 72 ≤ t ^ 6 := pow_le_pow_of_le_one t0.le t1 (by norm_num)
      _ ≤ (1 / 2) ^ 6 := pow_le_pow_left₀ t0.le ht.2 6
      _ = 1 / 64 := by norm_num
  obtain ⟨w, w1, w2⟩ := exists_rat_btwn (show t ^ 72 < 2 * t ^ 72 by linarith)
  have w0 : (0 : ℝ) < w := p0.trans w1
  obtain ⟨z, z1, z2⟩ := exists_rat_btwn
    (show -(2 * t⁻¹) - 3 * (w : ℝ) < -(2 * t⁻¹) - 2 * w by linarith)
  let n := ⌈(2 * t⁻¹ - z) / w⌉₊
  have r0 : 0 ≤ (2 * t⁻¹ - z) / w := div_nonneg (by linarith) w0.le
  have n1 : (2 * t⁻¹ - z) / w ≤ n := Nat.le_ceil _
  have n2 : (n : ℝ) < (2 * t⁻¹ - z) / w + 1 := Nat.ceil_lt_add_one r0
  have n3 := (div_le_iff₀ w0).1 n1
  have n4 : (n : ℝ) * w < 2 * t⁻¹ - z + w := by
    have := mul_lt_mul_of_pos_right n2 w0
    rwa [add_mul, div_mul_cancel₀ _ w0.ne', one_mul] at this
  have e1 : 8 * t⁻¹ ^ 81 * t ^ 80 = 8 * t⁻¹ := by
    rw [pow_succ, mul_assoc, mul_right_comm, ← mul_pow, inv_mul_cancel₀ t0.ne', one_pow, one_mul]
  have e2 : t⁻¹ * 4 ≤ t⁻¹ ^ 120 := by
    calc t⁻¹ * 4 ≤ t⁻¹ * t⁻¹ ^ 2 := by gcongr; nlinarith
      _ = t⁻¹ ^ 3 := by ring
      _ ≤ t⁻¹ ^ 120 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨w, z, n, w1.le, w2.le, ?_, ⟨by exact_mod_cast w0, by linarith, z1.le, by linarith,
    by linarith, by linarith, half_pos ht, ?_, by linarith, by rw [e1]; linarith⟩⟩
  · have a1 : (n : ℝ) * t ^ 72 ≤ 8 * t⁻¹ := by
      have : (n : ℝ) * t ^ 72 ≤ n * w := by gcongr
      linarith
    calc (n : ℝ) = n * t ^ 72 * t⁻¹ ^ 72 := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ t0.ne', one_pow, mul_one]
      _ ≤ 8 * t⁻¹ * t⁻¹ ^ 72 := by gcongr
      _ = _ := by ring
  · have : t ^ 76 ≤ t ^ 72 := pow_le_pow_of_le_one t0.le t1 (by norm_num)
    unfold half
    linarith

/-- The arithmetic of the powers. -/
lemma powers {t C D₁ D₂ c A Bb n m w j : ℝ} (ht : t ∈ Small) (hC : 0 ≤ C) (h1 : 0 ≤ D₁)
    (h2 : 0 ≤ D₂) (hc : 0 ≤ c) (hn0 : 0 ≤ n) (hm : 0 ≤ m) (hj : 0 ≤ j) (hw : t ^ 72 ≤ w)
    (hw' : w ≤ 2 * t ^ 72) (hn : n ≤ 8 * t⁻¹ ^ 73) (hA0 : 0 ≤ A) (hB0 : 0 ≤ Bb)
    (hA : A ≤ t⁻¹ * (11 + (2 * t ^ 35) ^ 2 / w) + n * (c * t ^ 300))
    (hB : Bb ≤ t⁻¹ * (j * (10 * w + 2 * (2 * t ^ 35) ^ 2)) + c * t ^ 300) :
    8 * C * (t ^ 35) ^ 2 * (m * ((A + n * (D₁ * t ^ 300)) * (Bb + D₁ * t ^ 300) +
      n * (D₁ * t ^ 300))) + n * (24 * C * (D₁ * t ^ 300) + 36 * C * (D₂ * t ^ 300)) ≤
    (8 * C * (m * ((15 + 8 * c + 8 * D₁) * (28 * j + c + D₁) + 8 * D₁)) +
      8 * (24 * C * D₁ + 36 * C * D₂)) * t ^ 132 := by
  have t0 := ht.1
  have t1 := small_le ht
  have i1 : 1 ≤ t⁻¹ := (one_le_inv₀ t0).2 t1
  have p0 : 0 < t ^ 72 := by positivity
  have w0 : 0 < w := p0.trans_le hw
  have le {a b : ℕ} (h : a ≤ b) : t ^ b ≤ t ^ a := pow_le_pow_of_le_one t0.le t1 h
  have big (x : ℝ) (hx : 0 ≤ x) : n * (x * t ^ 300) ≤ 8 * x * t ^ 227 := by
    calc n * (x * t ^ 300) ≤ 8 * t⁻¹ ^ 73 * (x * t ^ 300) := by gcongr
      _ = 8 * x * (t⁻¹ ^ 73 * t ^ 300) := by ring
      _ = _ := by rw [inv_pow_mul t0 (by norm_num)]
  have l227 : t ^ 227 ≤ 1 := pow_le_one₀ t0.le t1
  have s1 : 1 ≤ t⁻¹ ^ 3 := one_le_pow₀ i1
  have s2 : t⁻¹ ≤ t⁻¹ ^ 3 := by simpa using pow_le_pow_right₀ i1 (by norm_num : 1 ≤ 3)
  have q1 : (2 * t ^ 35) ^ 2 / w ≤ 4 * t⁻¹ ^ 2 := by
    rw [div_le_iff₀ w0]
    calc (2 * t ^ 35) ^ 2 = 4 * t ^ 70 := by ring
      _ = 4 * (t⁻¹ ^ 2 * t ^ 72) := by rw [inv_pow_mul t0 (by norm_num)]
      _ = 4 * t⁻¹ ^ 2 * t ^ 72 := by ring
      _ ≤ _ := by gcongr
  have A1 : A + n * (D₁ * t ^ 300) ≤ (15 + 8 * c + 8 * D₁) * t⁻¹ ^ 3 := by
    have a1 : t⁻¹ * (11 + (2 * t ^ 35) ^ 2 / w) ≤ 15 * t⁻¹ ^ 3 := by
      calc _ ≤ t⁻¹ * (11 + 4 * t⁻¹ ^ 2) := by gcongr
        _ = 11 * t⁻¹ + 4 * t⁻¹ ^ 3 := by ring
        _ ≤ _ := by linarith
    have a2 : n * (c * t ^ 300) ≤ 8 * c * t⁻¹ ^ 3 :=
      (big c hc).trans (mul_le_mul_of_nonneg_left (l227.trans s1) (by positivity))
    have a3 : n * (D₁ * t ^ 300) ≤ 8 * D₁ * t⁻¹ ^ 3 :=
      (big D₁ h1).trans (mul_le_mul_of_nonneg_left (l227.trans s1) (by positivity))
    calc _ ≤ 15 * t⁻¹ ^ 3 + 8 * c * t⁻¹ ^ 3 + 8 * D₁ * t⁻¹ ^ 3 := by linarith
      _ = _ := by ring
  have B1 : Bb + D₁ * t ^ 300 ≤ (28 * j + c + D₁) * t ^ 69 := by
    have b1 : t⁻¹ * (j * (10 * w + 2 * (2 * t ^ 35) ^ 2)) ≤ 28 * j * t ^ 69 := by
      calc _ ≤ t⁻¹ * (j * (10 * (2 * t ^ 72) + 2 * (2 * t ^ 35) ^ 2)) := by gcongr
        _ = t⁻¹ * (j * (20 * t ^ 72 + 8 * t ^ 70)) := by ring
        _ ≤ t⁻¹ * (j * (20 * t ^ 70 + 8 * t ^ 70)) := by
            have := le (by norm_num : 70 ≤ 72)
            gcongr
        _ = 28 * j * (t⁻¹ ^ 1 * t ^ 70) := by ring
        _ = 28 * j * t ^ 69 := by rw [inv_pow_mul t0 (by norm_num)]
    have b2 : c * t ^ 300 ≤ c * t ^ 69 := mul_le_mul_of_nonneg_left (le (by norm_num)) hc
    have b3 : D₁ * t ^ 300 ≤ D₁ * t ^ 69 := mul_le_mul_of_nonneg_left (le (by norm_num)) h1
    calc _ ≤ 28 * j * t ^ 69 + c * t ^ 69 + D₁ * t ^ 69 := by linarith
      _ = _ := by ring
  have P1 : (A + n * (D₁ * t ^ 300)) * (Bb + D₁ * t ^ 300) + n * (D₁ * t ^ 300) ≤
      ((15 + 8 * c + 8 * D₁) * (28 * j + c + D₁) + 8 * D₁) * t ^ 66 := by
    have c1 := mul_le_mul A1 B1 (by positivity) (by positivity)
    have c2 : n * (D₁ * t ^ 300) ≤ 8 * D₁ * t ^ 66 :=
      (big D₁ h1).trans (mul_le_mul_of_nonneg_left (le (by norm_num)) (by positivity))
    calc _ ≤ (15 + 8 * c + 8 * D₁) * t⁻¹ ^ 3 * ((28 * j + c + D₁) * t ^ 69) +
          8 * D₁ * t ^ 66 := add_le_add c1 c2
      _ = (15 + 8 * c + 8 * D₁) * (28 * j + c + D₁) * (t⁻¹ ^ 3 * t ^ 69) +
          8 * D₁ * t ^ 66 := by ring
      _ = _ := by rw [inv_pow_mul t0 (by norm_num)]; ring
  have P2 : n * (24 * C * (D₁ * t ^ 300) + 36 * C * (D₂ * t ^ 300)) ≤
      8 * (24 * C * D₁ + 36 * C * D₂) * t ^ 132 := by
    calc _ = n * ((24 * C * D₁ + 36 * C * D₂) * t ^ 300) := by ring
      _ ≤ 8 * (24 * C * D₁ + 36 * C * D₂) * t ^ 227 := big _ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le (by norm_num)) (by positivity)
  set a := (15 + 8 * c + 8 * D₁) * (28 * j + c + D₁) + 8 * D₁ with ha
  have a0 : 0 ≤ a := by positivity
  calc _ ≤ 8 * C * (t ^ 35) ^ 2 * (m * (a * t ^ 66)) +
        8 * (24 * C * D₁ + 36 * C * D₂) * t ^ 132 := by gcongr
    _ = 8 * C * (m * a) * t ^ 136 + 8 * (24 * C * D₁ + 36 * C * D₂) * t ^ 132 := by ring
    _ ≤ 8 * C * (m * a) * t ^ 132 + 8 * (24 * C * D₁ + 36 * C * D₂) * t ^ 132 := by
        have := le (by norm_num : 132 ≤ 136)
        gcongr
    _ = _ := by ring

section Both

variable {Ω₁ Ω₂ S : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace S]
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {Q : Measure S} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q] {K₁ : ℝ → Ω₁ → ℝ → ℝ → ℝ}
  {K₂ : ℝ → Ω₂ → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ}

/-- All exceptional events of one short step. -/
theorem calm_order (hB : TwoSidedMotion Q B) (hy : StepHypotheses P₁ K₁ P₂ K₂ Q B) (N : ℕ) :
    ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧ ∀ t ∈ Small, t ≤ t₀ → ∀ w : ℚ, (w : ℝ) ≤ 2 * t ^ 72 →
      Calm (kerLaw P₁ K₁ t) (kerLaw P₂ (transposed K₂) t) (pathLaw Q B) w t⁻¹ (t ^ 35)
        (C * t ^ N) := by
  have p0 {t : ℝ} (ht : t ∈ Small) : 0 < t ^ 120 := pow_pos ht.1 _
  have p1 {t : ℝ} (ht : t ∈ Small) : t ^ 120 ≤ 1 := pow_le_one₀ ht.1.le (small_le ht)
  have mT (t : ℝ) (ht : t ∈ Small) : Measurable (transposed K₂ (t ^ 120)) :=
    measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => (measurable_pi_apply x).comp
      ((measurable_pi_apply y).comp (kernel_meas hy.second ht))
  obtain ⟨C₁, t₁, c₁, h₁, N₁⟩ := near_order hB hy.confined (fun t ht => kernel_meas hy.first ht)
    (fun t ht => kernel_cont hy.first ht) (fun t ht => finite_forward hB hy.first (p0 ht) (p1 ht)) N
  obtain ⟨C₂, t₂, c₂, h₂, N₂⟩ := near_order hB hy.confinedReverse mT
    (fun t ht ω => (kernel_cont hy.second ht ω).comp continuous_swap)
    (fun t ht => finite_reverse hB (mT t ht) hy.confinedReverse (p0 ht) (p1 ht)) N
  obtain ⟨C₃, c₃, N₃⟩ := steady_order hB N
  refine ⟨C₁ + C₂ + C₃, min t₁ t₂, by positivity, lt_min h₁ h₂, fun t ht hs w hw => ?_⟩
  have tN : 0 < t ^ N := pow_pos ht.1 _
  exact ⟨(N₃ t ht w hw).trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith)), path_bdd hB _,
    (N₁ t ht (hs.trans (min_le_left _ _))).trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith)),
    (N₂ t ht (hs.trans (min_le_right _ _))).trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith))⟩

/-- The law of the shift. -/
lemma shift_prob {j : ℕ} (hj : 1 ≤ j) :
    IsProbabilityMeasure ((j : ℝ≥0∞) • volume.restrict (Icc (0 : ℝ) (1 / j))) := by
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  refine ⟨?_⟩
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, smul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul j0.le, mul_one_div_cancel j0.ne',
    ENNReal.ofReal_one]

/-- **One short step after the average over the shift.** -/
theorem short_step (hB : TwoSidedMotion Q B) (hy : StepHypotheses P₁ K₁ P₂ K₂ Q B)
    (lev : RelativeLevel P₁ K₁ P₂ K₂ Q B 1) {ψ : ℝ → ℝ} {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {C : ℝ}
    (T : Tests ψ φ C) (x : Fin m → ℚ) {j : ℕ} (hj : 1 ≤ j) :
    ∃ C' t₀ : ℝ, 0 ≤ C' ∧ 0 < t₀ ∧ ∀ t ∈ Small, t ≤ t₀ → ∀ k : Ω₂ → ℝ → ℝ → ℝ, Measurable k →
      (∀ ω, Continuous (uncurry (k ω))) →
      (∀ b, IdentDistrib (fun ω x y => k ω (x + b) (y + b)) k P₂ P₂) →
      ∀ u : ℝ → ℝ, Continuous u → ∃ g : ℝ × Ω₂ → ℝ,
        Integrable g (((j : ℝ≥0∞) • volume.restrict (Icc (0 : ℝ) (1 / j))).prod P₂) ∧
        ∫ z, g z ∂((j : ℝ≥0∞) • volume.restrict (Icc (0 : ℝ) (1 / j))).prod P₂ ≤ C' * t ^ 132 ∧
        ∀ δ ∈ Icc (0 : ℝ) 1, ∀ ω,
          |pairMean ψ φ (kerLaw P₁ K₁ t) (pathLaw Q B) t⁻¹ (pathQ u)
              (fun i => pathQ (k ω (x i + δ))) -
            pairMean ψ φ (kerLaw P₂ K₂ t) (pathLaw Q B) t⁻¹ (pathQ u)
              (fun i => pathQ (k ω (x i + δ)))| ≤ g (δ, ω) := by
  classical
  obtain ⟨D₂, d₂, KIT⟩ := kit_order hB hy lev 300
  obtain ⟨D₁, t₁, d₁, h₁, CALM⟩ := calm_order hB hy 300
  set c := Real.exp (((300 : ℕ) : ℝ) * (((300 : ℕ) : ℝ) + 1) / 2 * 128) with hc
  have c0 : 0 < c := Real.exp_pos _
  clear_value c
  have C0 := T.pos
  let X : ℝ := ∑ i, |(x i : ℝ)|
  have X0 : 0 ≤ X := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hX (i) : |(x i : ℝ)| ≤ X :=
    Finset.single_le_sum (f := fun i => |(x i : ℝ)|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have j0 : (0 : ℝ) ≤ j := by positivity
  refine ⟨8 * C * (m * ((15 + 8 * c + 8 * D₁) * (28 * j + c + D₁) + 8 * D₁)) +
      8 * (24 * C * D₁ + 36 * C * D₂), min t₁ (1 / (3 + 2 * X)), by positivity,
    lt_min h₁ (by positivity), fun t ht hs k mk ck tr u hu => ?_⟩
  · have t0 := ht.1
    have t1 := small_le ht
    have i1 : 1 ≤ t⁻¹ := (one_le_inv₀ t0).2 t1
    have big : 3 + 2 * X ≤ t⁻¹ := by
      rw [le_inv_comm₀ (by positivity) t0, ← one_div]
      exact hs.trans (min_le_right _ _)
    obtain ⟨w, z₀, n, w1, w2, n1, fr⟩ := frame_exists ht
    have kit := KIT t ht w _ w1 le_rfl
    have cm := CALM t ht (hs.trans (min_le_left _ _)) w w2
    have Δ0 : 0 < t ^ 35 := by positivity
    have T0 : 0 < t ^ 300 := by positivity
    have w0 : (0 : ℝ) < w := by exact_mod_cast fr.w0
    have e (N : ℕ) : c / t⁻¹ ^ N = c * t ^ N := by rw [inv_pow, div_inv_eq_mul]
    obtain ⟨I, α, α0, αs, place, H⟩ := compare_all hB T fr kit cm (by positivity) (by positivity)
      Δ0 (inv_pos.2 t0) 300 hu
    rw [← hc, e] at αs
    have p72 : t ^ 72 ≤ 1 / 64 := by
      calc t ^ 72 ≤ t ^ 6 := pow_le_pow_of_le_one t0.le t1 (by norm_num)
        _ ≤ (1 / 2) ^ 6 := pow_le_pow_left₀ t0.le ht.2 6
        _ = 1 / 64 := by norm_num
    have p70 : (2 * t ^ 35) ^ 2 ≤ 1 / 16 := by
      calc (2 * t ^ 35) ^ 2 = 4 * t ^ 70 := by ring
        _ ≤ 4 * t ^ 6 := by gcongr 4 * ?_; exact pow_le_pow_of_le_one t0.le t1 (by norm_num)
        _ ≤ 4 * (1 / 2) ^ 6 := by gcongr; exact ht.2
        _ = 1 / 16 := by norm_num
    have av (κ : Fin n) (i : Fin m) : ∃ β : ℝ × Ω₂ → ℝ, κ ∈ I → Measurable β ∧ (∀ z, 0 ≤ β z ∧
        β z ≤ t⁻¹ + c * t ^ 300) ∧ (∀ δ ∈ Icc (0 : ℝ) 1, ∀ ω,
          ∀ y ∈ Icc ((z₀ : ℝ) + (κ : ℕ) * w - 4 * w) (z₀ + (κ : ℕ) * w + 6 * w),
            Q.real {σ | (fun y => -B σ y) ∈ near (Icc (-(2 * t⁻¹)) (2 * t⁻¹)) (k ω (x i + δ))
              (2 * t ^ 35) y} ≤ β (δ, ω)) ∧
        ∫ z, β z ∂((j : ℝ≥0∞) • volume.restrict (Icc (0 : ℝ) (1 / j))).prod P₂ ≤
          t⁻¹ * (j * (10 * w + 2 * (2 * t ^ 35) ^ 2)) + c * t ^ 300 := by
      by_cases hκ : κ ∈ I
      · have b1 := abs_le.1 (place κ hκ)
        have b2 := abs_le.1 (hX i)
        obtain ⟨β, m1, m2, m3, m4⟩ := average hB mk ck tr (a := x i)
          (p := (z₀ : ℝ) + (κ : ℕ) * w - 4 * w) (q := z₀ + (κ : ℕ) * w + 6 * w)
          (m := t⁻¹ + 2 + X) (E := Icc (-(2 * t⁻¹)) (2 * t⁻¹)) (by linarith)
          (show 0 < 2 * t ^ 35 by positivity) (inv_pos.2 t0)
          (fun v hv => abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
          (fun v hv => by
            have := abs_le.1 hv
            exact ⟨by linarith [this.1], by linarith [this.2]⟩) 300 hj
        rw [← hc, e] at m2 m4
        refine ⟨β, fun _ => ⟨m1, m2, m3, m4.trans (le_of_eq ?_)⟩⟩
        ring
      · exact ⟨0, fun h => absurd h hκ⟩
    choose β hβ using av
    let ν := ((j : ℝ≥0∞) • volume.restrict (Icc (0 : ℝ) (1 / j))).prod P₂
    have : IsProbabilityMeasure ν := by
      have := shift_prob hj
      infer_instance
    set η := D₁ * t ^ 300 with hη
    have η0 : 0 ≤ η := by positivity
    set R := n * (24 * C * η + 36 * C * (D₂ * t ^ 300)) with hR
    set Bb := t⁻¹ * (j * (10 * w + 2 * (2 * t ^ 35) ^ 2)) + c * t ^ 300 with hBb
    have Bb0 : 0 ≤ Bb := by positivity
    have ib (κ : Fin n) (i : Fin m) (hκ : κ ∈ I) : Integrable (β κ i) ν := by
      obtain ⟨m1, m2, -, -⟩ := hβ κ i hκ
      exact .of_bound m1.aestronglyMeasurable (t⁻¹ + c * t ^ 300) (.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (m2 z).1]; exact (m2 z).2)
    let G : ℝ × Ω₂ → ℝ := fun z => ∑ κ ∈ I, ∑ i, ((α κ + η) * (β κ i z + η) + η)
    have ie (κ : Fin n) (i : Fin m) (hκ : κ ∈ I) : Integrable (fun z => β κ i z + η) ν :=
      (ib κ i hκ).add (integrable_const η)
    have term (κ : Fin n) (i : Fin m) (hκ : κ ∈ I) :
        Integrable (fun z => (α κ + η) * (β κ i z + η) + η) ν :=
      ((ie κ i hκ).const_mul (α κ + η)).add (integrable_const η)
    have iG : Integrable G ν := integrable_finsetSum _ fun κ hκ => integrable_finsetSum _ fun i _ =>
      term κ i hκ
    have vG : ∫ z, G z ∂ν ≤ m * ((∑ κ ∈ I, α κ + n * η) * (Bb + η) + n * η) := by
      have one (κ : Fin n) (i : Fin m) (hκ : κ ∈ I) :
          ∫ z, ((α κ + η) * (β κ i z + η) + η) ∂ν ≤ (α κ + η) * (Bb + η) + η := by
        have a := α0 κ
        rw [integral_add ((ie κ i hκ).const_mul (α κ + η))
          (integrable_const η), integral_const_mul,
          integral_add (ib κ i hκ) (integrable_const η)]
        simp only [integral_const, probReal_univ, one_smul]
        have := (hβ κ i hκ).2.2.2
        gcongr
      have card : (I.card : ℝ) ≤ n := by
        have := Finset.card_le_univ I
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      calc ∫ z, G z ∂ν = ∑ κ ∈ I, ∑ i, ∫ z, ((α κ + η) * (β κ i z + η) + η) ∂ν := by
            rw [integral_finsetSum _ fun κ hκ => integrable_finsetSum _ fun i _ => term κ i hκ]
            exact Finset.sum_congr rfl fun κ hκ => integral_finsetSum _ fun i _ => term κ i hκ
        _ ≤ ∑ κ ∈ I, ∑ _i : Fin m, ((α κ + η) * (Bb + η) + η) :=
            Finset.sum_le_sum fun κ hκ => Finset.sum_le_sum fun i _ => one κ i hκ
        _ = m * ((∑ κ ∈ I, α κ + I.card * η) * (Bb + η) + I.card * η) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
              Finset.sum_add_distrib]
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by gcongr
    refine ⟨fun z => 8 * C * (t ^ 35) ^ 2 * G z + R, (iG.const_mul _).add (integrable_const R),
      ?_, fun δ hδ ω => ?_⟩
    · change ∫ z, (8 * C * (t ^ 35) ^ 2 * G z + R) ∂ν ≤ _
      rw [integral_add (iG.const_mul _) (integrable_const R), integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      refine le_trans ?_ (powers ht C0.le d₁ d₂ c0.le (Nat.cast_nonneg n) (Nat.cast_nonneg m) j0
        w1 w2 n1 (Finset.sum_nonneg fun κ _ => α0 κ) Bb0 αs le_rfl)
      gcongr
    · exact H (fun i => k ω (x i + δ)) (fun κ i => β κ i (δ, ω))
        (fun i => (ck ω).comp (by fun_prop : Continuous fun y : ℝ => ((x i + δ, y) : ℝ × ℝ)))
        fun κ hκ i y hy => (hβ κ i hκ).2.2.1 δ hδ ω y hy

end Both

end TetrominoDeposition.Goe.Jump

/-
Le Chen. L:mix-rate, the upper half of (E:mix-24) at the scales k. There are
k³ segments of ⌈k/α⌉ physical units, each cut into ⌈k^τ⌉ windows, with τ = 1/(2(1+D)) and D the
exponent of the motion bound. The constants come before the fraction.
-/
module

public import TetrominoDeposition.Mix.FastPathRate.Likely
public import TetrominoDeposition.Mix.FastPathRate.Boost
public import TetrominoDeposition.Mix.FastPathRate.One
public import TetrominoDeposition.Mix.LocalMotion.Straight

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.FastPathRate

open Graphical Cell Cell.Extra
open Ages (Diagram)
open Ages.SpeedInputProof (d_pos')
open Bridge (clock)

universe v

/-- A stretched exponential beats every power, along the integers. -/
lemma decay (n : ℕ) {c η : ℝ} (hc : 0 < c) (hη : 0 < η) : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    (k : ℝ) ^ n * Real.exp (-(c * √(k : ℝ))) < η := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 * n : ℕ) : ℝ) c hc).comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (h.eventually_lt_const hη)
  refine ⟨k₀, fun k hk => lt_of_eq_of_lt ?_ (hk₀ k hk)⟩
  simp only [Function.comp_apply]
  rw [Real.rpow_natCast, pow_mul, Real.sq_sqrt (Nat.cast_nonneg k), neg_mul]

/-- The numbers of one scale. -/
structure Numbers (α τ D : ℝ) (k K M : ℕ) (ρ : ℝ) : Prop where
  len : (k : ℝ) ≤ α * K ∧ α * K ≤ 2 * k
  cuts : 1 ≤ (M : ℝ) ∧ (M : ℝ) ≤ 2 * k
  root : 2 ≤ √(k : ℝ) ∧ √(k : ℝ) ≤ k
  thin : √(k : ℝ) ≤ (k : ℝ) ^ (1 - τ)
  win : (k : ℝ) ^ (1 - τ) / 2 ≤ ρ ∧ ρ ≤ 2 * (k : ℝ) ^ (1 - τ)
  tol : √(k : ℝ) / 2 ≤ ((k : ℝ) ^ (-τ)) ^ D * ρ
  drift : (k : ℝ) ^ (-τ) * (α * K) ≤ 2 * (k : ℝ) ^ (1 - τ)

lemma numbers {α D : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hD : 0 < D) {k : ℕ} (hk : 4 ≤ k) :
    let τ := 1 / (2 * (1 + D))
    let K := ⌈(k : ℝ) / α⌉₊
    let M := ⌈(k : ℝ) ^ τ⌉₊
    Numbers α τ D k K M (α * K / M) := by
  intro τ K M
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hτ : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 / 2 := by
    simp only [τ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hs : √(k : ℝ) = (k : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have t0 : 0 < (k : ℝ) ^ τ := Real.rpow_pos_of_pos hk0 _
  have t1 : 1 ≤ (k : ℝ) ^ τ := Real.one_le_rpow hk1 hτ.le
  have tk : (k : ℝ) ^ τ ≤ k := by
    have := Real.rpow_le_rpow_of_exponent_le hk1 (show τ ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have x0 : 0 < (k : ℝ) ^ (1 - τ) := Real.rpow_pos_of_pos hk0 _
  have xt : (k : ℝ) ^ (1 - τ) * (k : ℝ) ^ τ = k := by
    rw [← Real.rpow_add hk0, sub_add_cancel, Real.rpow_one]
  have hK1 : (k : ℝ) / α ≤ K := Nat.le_ceil _
  have hK2 : (K : ℝ) < k / α + 1 := Nat.ceil_lt_add_one (by positivity)
  have l1 : (k : ℝ) ≤ α * K := by rwa [div_le_iff₀ hα, mul_comm] at hK1
  have l2 : α * K ≤ 2 * k := by
    have h := mul_le_mul_of_nonneg_left hK2.le hα.le
    rw [mul_add, mul_div_cancel₀ _ hα.ne'] at h
    linarith
  have M1 : (k : ℝ) ^ τ ≤ M := Nat.le_ceil _
  have M2 : (M : ℝ) < (k : ℝ) ^ τ + 1 := Nat.ceil_lt_add_one t0.le
  have M0 : (0 : ℝ) < M := t0.trans_le M1
  have w1 : (k : ℝ) ^ (1 - τ) / 2 ≤ α * K / M := by
    rw [le_div_iff₀ M0]
    have : (k : ℝ) ^ (1 - τ) * M ≤ (k : ℝ) ^ (1 - τ) * (2 * (k : ℝ) ^ τ) :=
      mul_le_mul_of_nonneg_left (by linarith) x0.le
    nlinarith
  have w2 : α * K / M ≤ 2 * (k : ℝ) ^ (1 - τ) := by
    rw [div_le_iff₀ M0]
    have : (k : ℝ) ^ (1 - τ) * (k : ℝ) ^ τ ≤ (k : ℝ) ^ (1 - τ) * M :=
      mul_le_mul_of_nonneg_left M1 x0.le
    nlinarith
  have d0 : 0 < (k : ℝ) ^ (-τ) := Real.rpow_pos_of_pos hk0 _
  refine ⟨⟨l1, l2⟩, ⟨t1.trans M1, by linarith⟩, ⟨?_, ?_⟩, ?_, ⟨w1, w2⟩, ?_, ?_⟩
  · exact Real.le_sqrt_of_sq_le (by linarith)
  · exact Real.sqrt_le_iff.mpr ⟨hk0.le, by nlinarith⟩
  · rw [hs]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  · have e : ((k : ℝ) ^ (-τ)) ^ D * (k : ℝ) ^ (1 - τ) = √(k : ℝ) := by
      rw [hs, ← Real.rpow_mul hk0.le, ← Real.rpow_add hk0]
      congr 1
      simp only [τ]
      field_simp
      ring
    calc √(k : ℝ) / 2 = ((k : ℝ) ^ (-τ)) ^ D * ((k : ℝ) ^ (1 - τ) / 2) := by rw [← e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w1 (Real.rpow_nonneg d0.le D)
  · have e : (k : ℝ) ^ (-τ) * k = (k : ℝ) ^ (1 - τ) := by
      rw [sub_eq_add_neg, add_comm, Real.rpow_add hk0, Real.rpow_one]
    have := mul_le_mul_of_nonneg_left l2 d0.le
    linarith

section parts

variable {S : Type v} [MeasurableSpace S]

/-- The score of the flat start is typical at the scale k. -/
lemma low_score {A c₃ : ℝ} (hA : 1 ≤ A) (hc₃ : 0 < c₃) (X : Diagram S)
    (St : ∀ L ε : ℝ, 1 ≤ L → 0 < ε → ε ≤ 1 →
      X.law.real {ω | ε * L < |X.score 0 L 0 0 ω - L * X.speed 0|} ≤
        2 * (2 + L) ^ A * Real.exp (-(c₃ * ε ^ 2 * L)))
    {k n : ℕ} {g L : ℝ} (hn : 4 * A ≤ n) (hk1 : 1 ≤ (k : ℝ)) (s2 : √(k : ℝ) ≤ k)
    (hg0 : 0 < g) (hg1 : g ≤ 1) (hgk : 1 ≤ g * k) (L1 : (k : ℝ) ^ 4 ≤ L)
    (L2 : L ≤ 2 * (k : ℝ) ^ 4)
    (g2 : (k : ℝ) ^ n * Real.exp (-(c₃ / 16 * √(k : ℝ))) < 1 / (4 * (2 * (4 : ℝ) ^ A))) :
    X.law.real {ω | g / 4 * L < |X.score 0 L 0 0 ω - L * X.speed 0|} ≤ 1 / 4 := by
  have hk0 : (0 : ℝ) < k := by linarith
  let Q := 2 * (4 : ℝ) ^ A
  have hQ : 0 < Q := by positivity
  have k4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hk1 (by norm_num)
  have k4' : (1 : ℝ) ≤ (k : ℝ) ^ 4 := hk1.trans k4
  have L0 : 0 < L := by linarith
  refine (St L (g / 4) (by linarith) (by positivity) (by linarith)).trans ?_
  have e1 : c₃ / 16 * √(k : ℝ) ≤ c₃ * (g / 4) ^ 2 * L := by
    have h1 : 1 ≤ (g * k) ^ 2 := one_le_pow₀ hgk
    have h2 : (k : ℝ) ^ 2 ≤ g ^ 2 * L := by
      calc (k : ℝ) ^ 2 ≤ (g * k) ^ 2 * (k : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) h1
        _ = g ^ 2 * (k : ℝ) ^ 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left L1 (by positivity)
    have h3 : √(k : ℝ) ≤ g ^ 2 * L := by nlinarith
    calc _ ≤ c₃ / 16 * (g ^ 2 * L) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have e2 : (2 + L) ^ A ≤ 4 ^ A * (k : ℝ) ^ n := by
    calc (2 + L) ^ A ≤ (4 * (k : ℝ) ^ 4) ^ A :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      _ = 4 ^ A * (k : ℝ) ^ (4 * A) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_mul hk0.le]
          norm_num
      _ ≤ 4 ^ A * (k : ℝ) ^ (n : ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hk1 hn) (by positivity)
      _ = _ := by rw [Real.rpow_natCast]
  calc _ ≤ 2 * (4 ^ A * (k : ℝ) ^ n) * Real.exp (-(c₃ / 16 * √(k : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left e2 (by norm_num))
          (Real.exp_le_exp.mpr (neg_le_neg e1)) (Real.exp_pos _).le (by positivity)
    _ = Q * ((k : ℝ) ^ n * Real.exp (-(c₃ / 16 * √(k : ℝ)))) := by simp only [Q]; ring
    _ ≤ Q * (1 / (4 * Q)) := mul_le_mul_of_nonneg_left g2.le hQ.le
    _ = 1 / 4 := by field_simp

/-- The path is confined with probability at least 1/2. -/
lemma conf_half (X : Diagram S) {K m M : ℕ} {ρ : Time} {δ g T L : ℝ} {B w₀ L₀ : ℕ} {d₀ : ℤ}
    (hKN : 0 < K) (hmN : 0 < m) (hMN : 0 < M) (hρ1 : 1 ≤ (ρ : ℝ)) (hδ : 0 < δ)
    (hcut : clock X ((M : Time) * ρ) = K)
    (hbox : Finset.Icc (-(8 * B : ℤ)) (8 * B) ⊆ Finset.Ico d₀ (d₀ + L₀))
    (hw : 2 * (24 * (ρ : ℝ) + δ * (M * ρ)) ≤ w₀)
    (hT : T = (m * K : ℕ)) (hLT : L = X.α * T)
    (bad : X.law.real {ω | ¬ Tame X K m M B ρ (24 * L) δ ω} ≤ 1 / 4)
    (low : X.law.real {ω | g / 4 * L < |X.score 0 L 0 0 ω - L * X.speed 0|} ≤ 1 / 4) :
    1 / 2 ≤ X.law.real {ω | fieldOf (X.N ω) (X.B ω) ∈
      confSet d₀ L₀ K m w₀ (initialLine 0) 0 ((flatSpeed X - X.d * (g / 4)) * T)} := by
  have hd : 0 < X.d := d_pos' X
  have hdd : X.d ^ 2 = X.α := d_sq X
  let c₀ := (flatSpeed X - X.d * (g / 4)) * T
  let E := {ω | fieldOf (X.N ω) (X.B ω) ∈ confSet d₀ L₀ K m w₀ (initialLine 0) 0 c₀}
  let F1 := {ω | ¬ Tame X K m M B ρ (24 * L) δ ω}
  let F2 := {ω | g / 4 * L < |X.score 0 L 0 0 ω - L * X.speed 0|}
  have cover : ∀ᵐ ω ∂X.law, ω ∈ E ∪ F1 ∪ F2 := by
    filter_upwards [search_event X.clocks.1] with ω hω
    by_cases h1 : ω ∈ F1
    · exact Or.inl (Or.inr h1)
    by_cases h2 : ω ∈ F2
    · exact Or.inr h2
    refine Or.inl (Or.inl ?_)
    refine tame_conf X d₀ L₀ hω.1 hKN hmN hMN (by exact_mod_cast zero_lt_one.trans_le hρ1)
      hδ.le hcut hbox hw (not_not.mp h1) ?_
    · have h3 : |X.score 0 L 0 0 ω - L * X.speed 0| ≤ g / 4 * L := not_lt.mp h2
      have h4 := (abs_le.mp h3).1
      have hs := flat_height X hω.1 (frac X * ((m * K : ℕ) : Time)) 0
      have eL : ((frac X * ((m * K : ℕ) : Time) : Time) : ℝ) = L := by
        rw [hLT, hT, NNReal.coe_mul, NNReal.coe_natCast]
        rfl
      rw [clock_frac, eL] at hs
      rw [hs] at h4
      have sp : X.speed 0 = flatSpeed X / X.d - X.drift := by
        rw [flatSpeed, Diagram.speed, zero_div]
      rw [sp, hLT, ← hdd] at h4
      refine le_of_mul_le_mul_left ?_ hd
      have e : X.d ^ 2 * T * (flatSpeed X / X.d - X.drift) =
          X.d * (flatSpeed X * T) - X.drift * (X.d ^ 2 * T) := by field_simp
      rw [e] at h4
      change X.d * ((flatSpeed X - X.d * (g / 4)) * T) ≤ X.d *
        flow realStep (X.N ω) (marks (X.B ω)) 0 (initialLine 0) ((m * K : ℕ) : Time) 0
      linarith
  have one : 1 ≤ X.law.real (E ∪ F1 ∪ F2) := by
    rw [← probReal_univ (μ := X.law)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (cover.mono fun ω h _ => h))
  have u1 := measureReal_union_le (μ := X.law) (E ∪ F1) F2
  have u2 := measureReal_union_le (μ := X.law) E F1
  change 1 / 2 ≤ X.law.real E
  have bad' : X.law.real F1 ≤ 1 / 4 := bad
  have low' : X.law.real F2 ≤ 1 / 4 := low
  linarith

/-- The four costs of a sample that is not tame, in the numbers of one scale. -/
lemma costs {k N : ℕ} {T L ρ C c z R : ℝ} (hC : 0 < C) (hc : 0 < c) (hk1 : 1 ≤ (k : ℝ))
    (hR : R = 1755 + 194 * C) (s2 : √(k : ℝ) ≤ k) (hN : (N : ℝ) ≤ 2 * (k : ℝ) ^ 4)
    (L1 : (k : ℝ) ^ 4 ≤ L) (L2 : L ≤ 2 * (k : ℝ) ^ 4) (T1 : L ≤ T)
    (hρ : √(k : ℝ) / 2 ≤ ρ) (hz : √(k : ℝ) / 2 ≤ z)
    (g1 : (k : ℝ) ^ 8 * Real.exp (-(min (1 / 2) (c / 4) * √(k : ℝ))) < 1 / (4 * R)) :
    585 * T * Real.exp (-T) + 3 * Real.exp (-(12 * L)) +
      N * (48 * L + 1) * (3 * Real.exp (-(12 * ρ))) +
      N * (48 * L + 1) * (C * Real.exp (-(c * z / 2))) ≤ 1 / 4 := by
  have hRp : 0 < R := by rw [hR]; positivity
  let c₁ := min (1 / 2) (c / 4)
  have k4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hk1 (by norm_num)
  have k4' : (1 : ℝ) ≤ (k : ℝ) ^ 4 := hk1.trans k4
  have L0 : 0 < L := by linarith
  have T0 : 0 < T := by linarith
  let G := (k : ℝ) ^ 8 * Real.exp (-(c₁ * √(k : ℝ)))
  have k8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have rt : 0 ≤ √(k : ℝ) := Real.sqrt_nonneg _
  have c12 : c₁ * √(k : ℝ) ≤ √(k : ℝ) / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (1 / 2) (c / 4)) rt
    linarith
  have c14 : c₁ * √(k : ℝ) ≤ c / 4 * √(k : ℝ) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) rt
  have toG {z : ℝ} (hz : c₁ * √(k : ℝ) ≤ z) : Real.exp (-z) ≤ G := by
    refine (Real.exp_le_exp.mpr (neg_le_neg hz)).trans ?_
    exact le_mul_of_one_le_left (Real.exp_pos _).le k8
  have cnt : (N : ℝ) * (48 * L + 1) ≤ 194 * (k : ℝ) ^ 8 := by
    calc _ ≤ 2 * (k : ℝ) ^ 4 * (97 * (k : ℝ) ^ 4) :=
          mul_le_mul hN (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have toG2 {z B : ℝ} (hB : 0 ≤ B) (hz : c₁ * √(k : ℝ) ≤ z) :
      (N : ℝ) * (48 * L + 1) * (B * Real.exp (-z)) ≤ 194 * B * G := by
    calc _ ≤ 194 * (k : ℝ) ^ 8 * (B * Real.exp (-(c₁ * √(k : ℝ)))) :=
          mul_le_mul cnt (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (neg_le_neg hz)) hB) (by positivity) (by positivity)
      _ = _ := by simp only [G]; ring
  have t1 : 585 * T * Real.exp (-T) ≤ 1170 * G := by
    have h1 : T ≤ 2 * Real.exp (T / 2) := by linarith [Real.add_one_le_exp (T / 2)]
    have h2 : Real.exp (T / 2) * Real.exp (-T) = Real.exp (-(T / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 585 * T * Real.exp (-T) ≤ 585 * (2 * Real.exp (T / 2)) * Real.exp (-T) := by gcongr
      _ = 1170 * Real.exp (-(T / 2)) := by rw [← h2]; ring
      _ ≤ 1170 * G := mul_le_mul_of_nonneg_left (toG (by linarith)) (by norm_num)
  have t2 : 3 * Real.exp (-(12 * L)) ≤ 3 * G :=
    mul_le_mul_of_nonneg_left (toG (by linarith)) (by norm_num)
  have t3 := toG2 (z := 12 * ρ) (B := 3) (by norm_num) (by linarith)
  have t4 := toG2 (z := c * z / 2) (B := C) hC.le (by
    have h : c * (√(k : ℝ) / 2) ≤ c * z := mul_le_mul_of_nonneg_left hz hc.le
    linarith)
  have h5 : R * G ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left g1.le hRp.le
    calc R * G ≤ R * (1 / (4 * R)) := this
      _ = 1 / 4 := by field_simp
  calc _ ≤ 1170 * G + 3 * G + 194 * 3 * G + 194 * C * G :=
        add_le_add (add_le_add (add_le_add t1 t2) t3) t4
    _ = R * G := by rw [hR]; ring
    _ ≤ _ := h5

/-- The boost at the scale k, in the numbers of that scale. -/
lemma boost_rate (X : Diagram S) {k K m w₀ L₀ : ℕ} {d₀ : ℤ} {g x T L : ℝ}
    (hKN : 0 < K) (hmN : 0 < m) (hwN : 1 ≤ w₀) (hmr : (m : ℝ) = (k : ℝ) ^ 3)
    (hk4r : (4 : ℝ) ≤ k) (hg0 : 0 < g) (hgk : 1 ≤ g * k) (hx : 2 ≤ x)
    (e0 : g ^ 2 * x * k = 1) (hw2 : (w₀ : ℝ) < 100 * x + 1) (l2 : (X.α : ℝ) * K ≤ 2 * k)
    (hT : T = (m * K : ℕ)) (hLT : L = X.α * T) (L1 : (k : ℝ) ^ 4 ≤ L)
    (conf : 1 / 2 ≤ X.law.real {ω | fieldOf (X.N ω) (X.B ω) ∈
      confSet d₀ L₀ K m w₀ (initialLine 0) 0 ((flatSpeed X - X.d * (g / 4)) * T)}) :
    stickyRate X (g / 4 / 2) ≤ 818 / k := by
  have hd : 0 < X.d := d_pos' X
  have hdd : X.d ^ 2 = X.α := d_sq X
  have ha : (0 : ℝ) < X.α := X.pos
  have ha1 : (X.α : ℝ) ≤ 1 := X.α.property.2
  have hk0 : (0 : ℝ) < k := by linarith
  have k3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have T0 : 0 < T := by rw [hT]; exact_mod_cast Nat.mul_pos hmN hKN
  have L0 : 0 < L := by rw [hLT]; positivity
  obtain ⟨lam, hlam⟩ : ∃ lam : Time, (lam : ℝ) = X.d * g :=
    ⟨Real.toNNReal _, Real.coe_toNNReal _ (by positivity)⟩
  have hd1 : X.d ≤ 1 := by
    by_contra h
    nlinarith [not_le.mp h]
  have big : 8 ≤ (lam : ℝ) * (m * K : ℕ) := by
    have h1 : L ≤ X.d * T := by
      rw [hLT, ← hdd]
      nlinarith [mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hd1)) T0.le]
    have h2 : (k : ℝ) ^ 3 ≤ g * (k : ℝ) ^ 4 := by
      calc (k : ℝ) ^ 3 ≤ g * k * (k : ℝ) ^ 3 := le_mul_of_one_le_left (by positivity) hgk
        _ = _ := by ring
    have h3 : (4 : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hk4r 3
    have h4 : g * (k : ℝ) ^ 4 ≤ g * (X.d * T) := mul_le_mul_of_nonneg_left (L1.trans h1) hg0.le
    calc (8 : ℝ) ≤ g * (X.d * T) := by linarith
      _ = _ := by rw [hlam, hT]; ring
  have hE : (lam : ℝ) ^ 2 * (m * ((2 * ((2 * w₀ : ℕ) : ℝ) + 1) * K)) ≤ 810 * (k : ℝ) ^ 3 := by
    have h1 : 2 * ((2 * w₀ : ℕ) : ℝ) + 1 ≤ 405 * x := by
      push_cast
      linarith
    calc (lam : ℝ) ^ 2 * (m * ((2 * ((2 * w₀ : ℕ) : ℝ) + 1) * K))
        = g ^ 2 * (k : ℝ) ^ 3 * ((2 * ((2 * w₀ : ℕ) : ℝ) + 1) * (X.α * K)) := by
          rw [hlam, mul_pow, hdd, hmr]; ring
      _ ≤ g ^ 2 * (k : ℝ) ^ 3 * (405 * x * (2 * k)) := by gcongr
      _ = 810 * (k : ℝ) ^ 3 * (g ^ 2 * x * k) := by ring
      _ = _ := by rw [e0, mul_one]
  have up := boost X d₀ L₀ hKN hmN hwN conf lam big hE
  have ec : (flatSpeed X - X.d * (g / 4)) * T + lam * (m * K : ℕ) / 2 =
      (flatSpeed X + X.d * (g / 4)) * (((m * K : ℕ) : Time) : ℝ) := by
    rw [hlam, NNReal.coe_natCast]
    rw [hT]
    ring
  rw [ec] at up
  have fin := rate_of_real X (b := g / 4) (by positivity) (Real.exp_pos _)
    (T := ((m * K : ℕ) : Time)) (by rw [NNReal.coe_natCast, ← hT]; exact T0) up
  rw [Real.log_exp, neg_neg, NNReal.coe_natCast, ← hT] at fin
  refine fin.trans ?_
  change (3 + 5 * (m : ℝ) + 810 * (k : ℝ) ^ 3) / (X.α * T) ≤ 818 / k
  rw [← hLT, hmr, div_le_div_iff₀ L0 hk0]
  calc (3 + 5 * (k : ℝ) ^ 3 + 810 * (k : ℝ) ^ 3) * k ≤ 818 * (k : ℝ) ^ 3 * k := by
        refine mul_le_mul_of_nonneg_right ?_ hk0.le
        linarith
    _ = 818 * (k : ℝ) ^ 4 := by ring
    _ ≤ 818 * L := by linarith

end parts

/-- **The rate at the scales k.** -/
theorem rateScale (hmp : UniformMotionPlain.{v}) : RateScale.{v} := by
  obtain ⟨D, C, c, hD, hC, hc, H⟩ := hmp
  obtain ⟨A, c₃, hA, hc₃, St⟩ := LocalMotion.straight_tail.{v}
  let τ := 1 / (2 * (1 + D))
  have hτ : 0 < τ := by positivity
  have hτ1 : τ < 1 := by
    simp only [τ]
    rw [div_lt_one (by positivity)]
    linarith
  let c₁ := min (1 / 2) (c / 4)
  have hc₁ : 0 < c₁ := lt_min (by norm_num) (by positivity)
  let R := 1755 + 194 * C
  have hR : 0 < R := by positivity
  let Q := 2 * (4 : ℝ) ^ A
  have hQ : 0 < Q := by positivity
  let n := ⌈4 * A⌉₊
  have hn : 4 * A ≤ n := Nat.le_ceil _
  obtain ⟨k₁, h₁⟩ := decay 8 hc₁ (show 0 < 1 / (4 * R) by positivity)
  obtain ⟨k₂, h₂⟩ := decay n (show 0 < c₃ / 16 by positivity) (show 0 < 1 / (4 * Q) by positivity)
  refine ⟨τ, 818, hτ, hτ1, by norm_num, max 4 (max k₁ k₂), fun k hk _ S _ X => ?_⟩
  simp only [max_le_iff] at hk
  obtain ⟨hk4, hk1', hk2'⟩ := hk
  have g1 := h₁ k hk1'
  have g2 := h₂ k hk2'
  have ha : (0 : ℝ) < X.α := X.pos
  have ha1 : (X.α : ℝ) ≤ 1 := X.α.property.2
  let K := ⌈(k : ℝ) / X.α⌉₊
  let M := ⌈(k : ℝ) ^ τ⌉₊
  have nu : Numbers X.α τ D k K M (X.α * K / M) := numbers ha ha1 hD hk4
  obtain ⟨⟨l1, l2⟩, ⟨m1, m2⟩, ⟨s1, s2⟩, th, ⟨w1, w2⟩, tol, dr⟩ := nu
  have hk4r : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hkN : 0 < k := by omega
  have hMN : 0 < M := by exact_mod_cast zero_lt_one.trans_le m1
  have hKr : (0 : ℝ) < K := by
    by_contra h
    have : (X.α : ℝ) * K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.mp h)
    linarith
  have hKN : 0 < K := by exact_mod_cast hKr
  let m := k ^ 3
  have hmN : 0 < m := pow_pos hkN 3
  have hmr : (m : ℝ) = (k : ℝ) ^ 3 := by simp [m]
  let ρ : Time := frac X * K / M
  have hρ : (ρ : ℝ) = X.α * K / M := by
    simp only [ρ, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
    rfl
  have hMρ : (M : Time) * ρ = frac X * K := by
    simp only [ρ]
    rw [mul_div_cancel₀]
    exact_mod_cast hMN.ne'
  have hMρr : (M : ℝ) * ρ = X.α * K := by
    rw [hρ]
    exact mul_div_cancel₀ _ (by linarith)
  have hcut : clock X ((M : Time) * ρ) = K := by rw [hMρ, clock_frac]
  have x0 : 0 < (k : ℝ) ^ (1 - τ) := by linarith
  have hρ1 : 1 ≤ (ρ : ℝ) := by rw [hρ]; linarith
  let δ := (k : ℝ) ^ (-τ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hk0 _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 (by linarith)
  -- the total length in sticky and in physical units
  let T : ℝ := (m * K : ℕ)
  have hT : T = (k : ℝ) ^ 3 * K := by simp only [T]; push_cast; rw [hmr]
  let L : ℝ := (m * M : ℕ) * ρ
  have hL : L = (k : ℝ) ^ 3 * (X.α * K) := by
    simp only [L]
    push_cast
    rw [mul_assoc, hMρr, hmr]
  have hLT : L = X.α * T := by rw [hL, hT]; ring
  have k3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1
  have k4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hk1 (by norm_num)
  have L1 : (k : ℝ) ^ 4 ≤ L := by
    rw [hL, pow_succ]
    exact mul_le_mul_of_nonneg_left l1 (by positivity)
  have L2 : L ≤ 2 * (k : ℝ) ^ 4 := by
    rw [hL]
    calc _ ≤ (k : ℝ) ^ 3 * (2 * k) := mul_le_mul_of_nonneg_left l2 (by positivity)
      _ = _ := by ring
  have T0 : 0 < T := by rw [hT]; positivity
  have T1 : L ≤ T := by rw [hLT]; exact mul_le_of_le_one_left T0.le ha1
  have L0 : 0 < L := by linarith
  -- the sample is not tame
  have cnt : ((m * M : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ 4 := by
    push_cast
    rw [hmr]
    calc _ ≤ (k : ℝ) ^ 3 * (2 * k) := mul_le_mul_of_nonneg_left m2 (by positivity)
      _ = _ := by ring
  have bad : X.law.real {ω | ¬ Tame X K m M (73 * (m * K)) ρ (24 * L) δ ω} ≤ 1 / 4 := by
    refine (tame_fail X hC hc (fun δ hδ hδ1 t r y hr hrt => H X.α X.pos δ hδ hδ1 t r y hr hrt S X
      rfl) hKN hmN hMN hρ1 hδ hδ1).trans ?_
    have h := costs (ρ := (ρ : ℝ)) (z := δ ^ D * ρ) hC hc hk1 rfl s2 cnt L1 L2 T1
      (by rw [hρ]; linarith) (by rw [hρ]; exact tol) g1
    rw [← mul_assoc c (δ ^ D) (ρ : ℝ)] at h
    exact h
  -- the score is typical
  let ν := 1 - τ / 2
  let g := (k : ℝ) ^ (-ν)
  have hg0 : 0 < g := Real.rpow_pos_of_pos hk0 _
  have hg1 : g ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 (by simp only [ν]; linarith)
  have hgk : 1 ≤ g * k := by
    have : g * k = (k : ℝ) ^ (τ / 2) := by
      simp only [g]
      nth_rewrite 2 [← Real.rpow_one (k : ℝ)]
      rw [← Real.rpow_add hk0]
      congr 1
      simp only [ν]
      ring
    rw [this]
    exact Real.one_le_rpow hk1 (by positivity)
  have low : X.law.real {ω | g / 4 * L < |X.score 0 L 0 0 ω - L * X.speed 0|} ≤ 1 / 4 :=
    low_score hA hc₃ X (fun L ε hL hε hε1 => St S X 0 (by simp) 0 L ε le_rfl hL hε hε1 0)
      hn hk1 s2 hg0 hg1 hgk L1 L2 g2
  -- the path is confined
  have hd : 0 < X.d := d_pos' X
  have hdd : X.d ^ 2 = X.α := d_sq X
  let c₀ := (flatSpeed X - X.d * (g / 4)) * T
  let w₀ := ⌈100 * (k : ℝ) ^ (1 - τ)⌉₊
  have hw1 : 100 * (k : ℝ) ^ (1 - τ) ≤ w₀ := Nat.le_ceil _
  have hw2 : (w₀ : ℝ) < 100 * (k : ℝ) ^ (1 - τ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hwN : 1 ≤ w₀ := Nat.ceil_pos.mpr (by positivity)
  let B := 73 * (m * K)
  let d₀ : ℤ := -(8 * (B : ℤ))
  let L₀ := 16 * B + 1
  have hbox : Finset.Icc (-(8 * B : ℤ)) (8 * B) ⊆ Finset.Ico d₀ (d₀ + L₀) := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    rw [Finset.mem_Ico]
    simp only [d₀, L₀]
    push_cast
    constructor <;> omega
  have conf : 1 / 2 ≤ X.law.real
      {ω | fieldOf (X.N ω) (X.B ω) ∈ confSet d₀ L₀ K m w₀ (initialLine 0) 0 c₀} := by
    exact conf_half X hKN hmN hMN hρ1 hδ hcut hbox (by rw [hMρr, hρ]; linarith) rfl hLT bad low
  -- the boost
  have e0 : g ^ 2 * (k : ℝ) ^ (1 - τ) * k = 1 := by
    simp only [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le, ← Real.rpow_add hk0]
    nth_rewrite 2 [← Real.rpow_one (k : ℝ)]
    rw [← Real.rpow_add hk0]
    convert Real.rpow_zero (k : ℝ) using 2
    simp only [ν]
    push_cast
    ring
  have eb : 1 / 8 * (k : ℝ) ^ (-(1 - τ / 2)) = g / 4 / 2 := by simp only [g, ν]; ring
  rw [eb]
  exact boost_rate X hKN hmN hwN hmr hk4r hg0 hgk (by linarith) e0 hw2 l2 rfl hLT L1 conf

/-- **`L:mix-rate` from the motion bound of L:mix-a12.** -/
theorem stickyRate_of_motion (h : UniformMotionPlain.{v}) : UniformStickyRate.{v} :=
  stickyRate_of rateOne (rateScale h)

end TetrominoDeposition.Mix.FastPathRate

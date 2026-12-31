/-
Le Chen. Proofs: the dyadic argument L:mix-doubling with the constants of
E:mix-16, P:mix-c6 with one variance for each fraction, and the cube, slope and fluctuation
bounds that follow. Book, Chapter 19. Statements in `Mix/DyadicTarget.lean`.
To double the time by joining two intervals of equal length, we follow the draft KPZ scaling for
ballistic deposition directed by James Stephens. Compare Section 7 of A conditional mean test for
the directed landscape, a manuscript of the FPP-fluctuations project.
-/
module

public import TetrominoDeposition.Mix.DyadicTarget
public import TetrominoDeposition.Mix.ScaleClosure
public import TetrominoDeposition.Endgame.DyadicCube
public import TetrominoDeposition.Ages.PhysicalScale
public import TetrominoDeposition.Speed.StrictClauses
public import TetrominoDeposition.Speed.StrictSpeedClosure
public import TetrominoDeposition.Cell.CommonStationaryClosure
public import TetrominoDeposition.Gaussian.WalkClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Profile)
open Ages (Diagram)
open Endgame.Dyadic (relative_error)

namespace DyadicSum

lemma log_near_one {y : ℝ} (h : |y - 1| ≤ 1/2) : |Real.log y| ≤ 2 * |y - 1| := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have y0 : 0 < y := by linarith
  have up := Real.log_le_sub_one_of_pos y0
  have lo := Real.log_le_sub_one_of_pos (inv_pos.2 y0)
  rw [Real.log_inv] at lo
  have a0 := abs_nonneg (y - 1)
  refine abs_le.2 ⟨?_, up.trans ((le_abs_self _).trans (by linarith))⟩
  have : y⁻¹ - 1 ≤ 2 * |y - 1| := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ y0]
    nlinarith [neg_abs_le (y - 1)]
  linarith

lemma pow_weight (δ : ℝ) (j : ℕ) : ((2:ℝ) ^ j) ^ (-δ) = ((2:ℝ) ^ (-δ)) ^ j := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

/-- From 2^k on, R(2^j)/2^j stays within exp(±E) of its value at 2^k, with E of E:mix-16. -/
lemma log_sum {c K δ : ℝ} {k : ℕ} (hc : 0 < c) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hT : K / c * ((2:ℝ) ^ k) ^ (-δ) ≤ 1) {R b : ℕ → ℝ} (hb : ∀ j, k ≤ j → 0 < b (2 ^ j))
    (h : ∀ j, k ≤ j → c * b (2 ^ j) ≤ R (2 ^ j) ∧
      |R (2 * 2 ^ j) - 2 * R (2 ^ j)| ≤ K * ((2:ℝ) ^ j) ^ (-δ) * b (2 ^ j))
    {j : ℕ} (hj : k ≤ j) :
    |Real.log (R (2 ^ j) / 2 ^ j) - Real.log (R (2 ^ k) / 2 ^ k)| ≤ dyadicError c K δ (2 ^ k) := by
  simp only [dyadicError, pow_weight] at hT h ⊢
  set q : ℝ := (2:ℝ) ^ (-δ)
  have q0 : 0 < q := by positivity
  have q1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.2 hδ)
  have d0 : 0 < 1 - q := sub_pos.2 q1
  have m0 : 0 ≤ K / c := by positivity
  have R0 (i : ℕ) (hi : k ≤ i) : 0 < R (2 ^ i) := (mul_pos hc (hb i hi)).trans_le (h i hi).1
  have key : |Real.log (R (2 ^ j) / 2 ^ j) - Real.log (R (2 ^ k) / 2 ^ k)| ≤
      K / c * ((q ^ k - q ^ j) / (1 - q)) := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have p0 := R0 j hj
      have p1 := R0 (j+1) (hj.trans j.le_succ)
      have r := relative_error p0 hc hK (pow_pos q0 j).le (h j hj).1 (h j hj).2
      have small : K / (2 * c) * q ^ j ≤ 1/2 := by
        have := (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one q0.le q1.le hj) m0).trans hT
        have e : K / (2 * c) * q ^ j = K / c * q ^ j / 2 := by field_simp
        linarith
      have s := (log_near_one (r.trans small)).trans (mul_le_mul_of_nonneg_left r (by norm_num))
      have e : R (2 * 2 ^ j) / (2 * R (2 ^ j)) =
          (R (2 ^ (j+1)) / 2 ^ (j+1)) / (R (2 ^ j) / 2 ^ j) := by
        rw [pow_succ' (2:ℕ), pow_succ' (2:ℝ)]; field_simp
      rw [e, Real.log_div (by positivity) (by positivity)] at s
      have t := abs_sub_le (Real.log (R (2 ^ (j+1)) / 2 ^ (j+1))) (Real.log (R (2 ^ j) / 2 ^ j))
        (Real.log (R (2 ^ k) / 2 ^ k))
      have g : 2 * (K / (2 * c) * q ^ j) + K / c * ((q ^ k - q ^ j) / (1 - q)) =
          K / c * ((q ^ k - q ^ (j+1)) / (1 - q)) := by
        rw [pow_succ]; field_simp; ring
      linarith
  refine key.trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ d0.le) m0
  linarith [pow_pos q0 j]

lemma first_power (n₀ : ℕ) (c K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, n₀ ≤ 2 ^ k ∧ K / c * ((2:ℝ) ^ k) ^ (-δ) ≤ 1 := by
  have h1 : Tendsto (fun k : ℕ => (2:ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have h2 : Tendsto (fun k : ℕ => K / c * ((2:ℝ) ^ k) ^ (-δ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hδ).comp h1).const_mul (K / c)
  obtain ⟨k, hk, hn⟩ := ((h2.eventually_le_const one_pos).and (eventually_ge_atTop n₀)).exists
  exact ⟨k, hn.trans Nat.lt_two_pow_self.le, hk⟩

/-- The bound for the variances at every length determines the variance per step. -/
lemma step_unique {μ : Gaussian.Law} {δ V : ℝ} {D D' : ℝ≥0} (hδ : 0 < δ)
    (h : Gaussian.StepBound μ δ D V) (h' : Gaussian.StepBound μ δ D' V) : D = D' := by
  have lim : Tendsto (fun l : ℕ => 2 * V * (l:ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul (2 * V)
  have le : |(D:ℝ) - D'| ≤ 0 := by
    refine ge_of_tendsto lim ((eventually_ge_atTop 1).mono fun l hl => ?_)
    have t := abs_sub_le (D:ℝ) ((∫ X : Profile ℝ, X l ^ 2 ∂μ) / l) D'
    rw [abs_sub_comm (D:ℝ) (_ / (l:ℝ))] at t
    linarith [(h l hl).2, (h' l hl).2]
  exact NNReal.coe_injective (sub_eq_zero.1 (abs_nonpos_iff.1 le))

end DyadicSum

open DyadicSum

/-- **L:mix-doubling** for functions, with the constants of E:mix-16. -/
theorem dyadicCube : DyadicCube := by
  intro c C K δ a b k hc hC hK hδ ha T hT R A hA haT hTb h x hx
  have T0 : 0 < T := by positivity
  have mem (j : ℕ) (hj : k ≤ j) : T ≤ (2:ℝ) ^ j := pow_le_pow_right₀ one_le_two hj
  have pos (y : ℝ) (hy : T ≤ y) : a ≤ A y := haT.trans (hA (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy)
  have dy (j : ℕ) (hj : k ≤ j) : c * A (2 ^ j) ^ 3 ≤ R (2 ^ j) ∧ R (2 ^ j) ≤ C * A (2 ^ j) ^ 3 ∧
      |R (2 * 2 ^ j) - 2 * R (2 ^ j)| ≤ K * ((2:ℝ) ^ j) ^ (-δ) * A (2 ^ j) ^ 3 := by
    simpa using h (2 ^ j) (by simpa using mem j hj)
  have R0 (j : ℕ) (hj : k ≤ j) : 0 < R (2 ^ j) :=
    (mul_pos hc (pow_pos (ha.trans_le (pos _ (mem j hj))) 3)).trans_le (dy j hj).1
  set E := dyadicError c K δ T with hE
  have near (j : ℕ) (hj : k ≤ j) : Real.exp (-E) * (R (2 ^ k) / T) ≤ R (2 ^ j) / 2 ^ j ∧
      R (2 ^ j) / 2 ^ j ≤ Real.exp E * (R (2 ^ k) / T) := by
    have s := abs_le.1 (log_sum (b := fun n => A n ^ 3) hc hK hδ hT
      (fun i hi => pow_pos (ha.trans_le (pos _ (by simpa using mem i hi))) 3)
      (fun i hi => by simpa using ⟨(dy i hi).1, (dy i hi).2.2⟩) hj)
    have u0 : 0 < R (2 ^ k) / T := div_pos (R0 k le_rfl) T0
    have v0 : 0 < R (2 ^ j) / 2 ^ j := div_pos (R0 j hj) (by positivity)
    rw [← Real.exp_log u0, ← Real.exp_log v0, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp, Real.exp_le_exp]
    constructor <;> linarith [s.1, s.2]
  have low : c * a ^ 3 / T ≤ R (2 ^ k) / T := div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le haT 3) hc.le).trans (dy k le_rfl).1) T0.le
  have high : R (2 ^ k) / T ≤ C * b ^ 3 / T := div_le_div_of_nonneg_right
    ((dy k le_rfl).2.1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (ha.le.trans haT) hTb 3) hC.le)) T0.le
  obtain ⟨j, j1, j2⟩ := exists_nat_pow_near ((one_le_pow₀ one_le_two).trans hx) one_lt_two
  have hj : k ≤ j := Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right₀ one_lt_two).1 (hx.trans_lt j2))
  have p0 : (0:ℝ) < 2 ^ j := by positivity
  have Tj := mem j hj
  have Tj' := mem (j+1) (hj.trans j.le_succ)
  constructor
  · have s := (mul_le_mul_of_nonneg_left low (Real.exp_pos (-E)).le).trans (near j hj).1
    rw [le_div_iff₀ p0] at s
    have m : A (2 ^ j) ^ 3 ≤ A x ^ 3 :=
      pow_le_pow_left₀ (ha.le.trans (pos _ Tj)) (hA (mem_Ici.2 Tj) (mem_Ici.2 hx) j1) 3
    have t := (s.trans (dy j hj).2.1).trans (mul_le_mul_of_nonneg_left m hC.le)
    have w0 : 0 ≤ Real.exp (-E) * (c * a ^ 3 / T) := by positivity
    have half : x / 2 ≤ 2 ^ j := by rw [pow_succ] at j2; linarith
    have r := (mul_le_mul_of_nonneg_left half w0).trans t
    calc cubeLow c C K δ a T * x = Real.exp (-E) * (c * a ^ 3 / T) * (x / 2) / C := by
          simp only [cubeLow, ← hE]; field_simp
      _ ≤ A x ^ 3 := (div_le_iff₀ hC).2 (r.trans_eq (mul_comm _ _))
  · have hj' := hj.trans j.le_succ
    have s := (near (j+1) hj').2.trans (mul_le_mul_of_nonneg_left high (Real.exp_pos E).le)
    rw [div_le_iff₀ (by positivity)] at s
    have m : A x ^ 3 ≤ A (2 ^ (j+1)) ^ 3 :=
      pow_le_pow_left₀ (ha.le.trans (pos _ hx)) (hA (mem_Ici.2 hx) (mem_Ici.2 Tj') j2.le) 3
    have t := ((mul_le_mul_of_nonneg_left m hc.le).trans (dy (j+1) hj').1).trans s
    have b0 : 0 < b := ha.trans_le (haT.trans hTb)
    have w0 : 0 ≤ Real.exp E * (C * b ^ 3 / T) := by positivity
    have twice : (2:ℝ) ^ (j+1) ≤ 2 * x := by rw [pow_succ]; linarith
    have r := t.trans (mul_le_mul_of_nonneg_left twice w0)
    calc A x ^ 3 ≤ Real.exp E * (C * b ^ 3 / T) * (2 * x) / c :=
          (le_div_iff₀ hc).2 ((mul_comm _ _).trans_le r)
      _ = cubeHigh c C K δ b T * x := by simp only [cubeHigh, ← hE]; field_simp

/-- **P:mix-c6**. One flat limit serves every diagram of the fraction, and it determines D. So D is
the same for every space, realization and age. -/
theorem responseOrderSupply.{v} : ResponseOrderSupply.{v} := by
  rintro ⟨lo, hi, δ₀, V, _, _, _, γ, e, K, s₀, hlo, hlh, hδ₀, -, -, -, -, -, hγ, he, hK, -, hm⟩
    hr hd
  obtain ⟨c, C, H, n₁, hc, hC, hH, h1, hr⟩ := hr lo hi hlo hlh
  obtain ⟨δ, K', n₂, hδ, hK', -, hd⟩ := hd lo hi γ e K ⌈s₀⌉₊ hlo hlh hγ he hK
  refine ⟨lo, hi, γ, e, K, c, C, K', δ, H, max ⌈s₀⌉₊ (max n₁ n₂), hlo, hlh, hγ, he, hK, hc, hC,
    hK', hδ, hH, h1.trans ((le_max_left _ _).trans (le_max_right _ _)), fun α hα => ?_⟩
  obtain ⟨S₀, m₀, P, hP, N, M, hM⟩ := Cell.bits_exist.{v} α
  let X₀ : Diagram S₀ := ⟨α, hα, P, hP, N, M, hM⟩
  obtain ⟨ν, hν⟩ := (Cell.stationaryInputs.{v} S₀ X₀).1
  obtain ⟨D, g1, g2, hD, -⟩ := hm S₀ X₀ ν hν
  refine ⟨D, ν, g1, g2, fun S _ X hX => ?_⟩
  have hν' : X.FlatLimit ν := Cell.CommonStationary.flatLimit_same X₀ X hX.symm hν
  obtain ⟨D', -, -, hD', -, hw⟩ := hm S X ν hν'
  obtain rfl := step_unique hδ₀ hD hD'
  refine ⟨hν', fun ξ _ w => ?_⟩
  have hM : MaximaClose X ν ξ γ e K ⌈s₀⌉₊ :=
    fun n A hn hA I hI hi f => (hw ξ w).2 n A (Nat.ceil_le.1 hn) hA I hI hi f
  refine ⟨fun n A hn => hM n A ((le_max_left _ _).trans hn), fun n A hn hA => ?_⟩
  have b1 : n₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have b2 : n₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨-, k0, k1, k2, k3⟩ := hr S X D g1 g2 ξ w n A b1 hA
  exact ⟨k0, k1, k2, hd S X ν hν' D g1 g2 ξ w hM n A b2 hA, k3⟩

/-- At the first age T the scale is at least one and at most √T, for every fraction. -/
theorem cubeSupply.{v} : CubeSupply.{v} := by
  rintro ⟨_, _, s₀, -, -, -, hs⟩
    ⟨lo, hi, γ, e, K₀, c, C, K, δ, H, n₀, hlo, -, -, -, -, hc, hC, hK, hδ, -, -, h⟩
  obtain ⟨k, hk, hT⟩ := first_power (max n₀ ⌈s₀⌉₊) c K hδ
  have T1 : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have T0 : (0:ℝ) < 2 ^ k := one_pos.trans_le T1
  have Ts : s₀ ≤ (2:ℝ) ^ k :=
    (Nat.le_ceil s₀).trans (by exact_mod_cast (le_max_right n₀ _).trans hk)
  have Tn (n : ℕ) (hn : (2:ℝ) ^ k ≤ n) : n₀ ≤ n :=
    ((le_max_left _ _).trans hk).trans (by exact_mod_cast hn)
  refine ⟨cubeLow c C K δ 1 (2 ^ k), max (cubeLow c C K δ 1 (2 ^ k))
    (cubeHigh c C K δ (Real.sqrt (2 ^ k)) (2 ^ k)), 2 ^ k,
    by unfold cubeLow; positivity, le_max_left _ _, T1, fun S _ X s B hsT hB => ?_⟩
  obtain ⟨D, ν, hD, -, h⟩ := h X.α X.pos
  obtain ⟨ξ, hξ, w⟩ := Gaussian.walkExists D (hlo.trans_le hD)
  have r := ((h S X rfl).2 ξ w).2
  have ex (x : ℝ) : ∃ A : ℝ, (2:ℝ) ^ k ≤ x → IsScale X x A := by
    by_cases hx : (2:ℝ) ^ k ≤ x
    · obtain ⟨A, hA, -⟩ := (hs S X x (Ts.trans hx)).1
      exact ⟨A, fun _ => hA⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose A hA using ex
  have q := dyadicCube c C K δ 1 (Real.sqrt (2 ^ k)) k hc hC hK.le hδ one_pos hT
    (fun n => responseAt X ξ n) A
    (fun x hx y hy hxy => (hA x hx).age_mono (T0.trans_le hx) hxy (hA y hy))
    (hA _ le_rfl).1 ((hA _ le_rfl).le_sqrt T0)
    (fun n hn => by
      have t := r n (A n) (Tn n hn) (hA n hn)
      exact ⟨t.2.1, t.2.2.1, by simpa using t.2.2.2.1⟩) s hsT
  rw [(hA s hsT).unique (T0.trans_le hsT) hB] at q
  exact ⟨q.1, q.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (T0.le.trans hsT))⟩

/-- K(z)/z² = A_s³/s at the age s = 1/(z K(z)), whose scale is 1/z. -/
theorem quadraticSupply.{v} : QuadraticSupply.{v} := by
  rintro - ⟨l, u, T, hl, hlu, hT, h⟩
  have T0 : 0 < T := one_pos.trans_le hT
  have r0 : 0 < Real.sqrt T := Real.sqrt_pos.2 T0
  refine ⟨l, u, 1 / Real.sqrt T, hl, hlu, by positivity, fun S _ X => ?_⟩
  have plus (z : ℝ) (z0 : 0 < z) (hz : z ≤ 1 / Real.sqrt T) :
      l * z ^ 2 ≤ X.speed z - X.speed 0 ∧ X.speed z - X.speed 0 ≤ u * z ^ 2 := by
    have K0 : 0 < X.speed z - X.speed 0 := sub_pos.2 (Speed.speed_gain X z0)
    set K := X.speed z - X.speed 0 with hK
    have s0 : 0 < 1 / (z * K) := by positivity
    have big : Real.sqrt T ≤ 1 / z := (le_one_div r0 z0).2 hz
    have sc : IsScale X (1 / (z * K)) (1 / z) := by
      refine ⟨(Real.one_le_sqrt.2 hT).trans big, ?_⟩
      rw [one_div_one_div, ← hK]
      field_simp
    have hs : T ≤ 1 / (z * K) :=
      (Real.sqrt_le_sqrt_iff s0.le).1 (big.trans (sc.le_sqrt s0))
    obtain ⟨h1, h2⟩ := h S X _ _ hs sc
    have m0 : 0 ≤ z ^ 3 * K := by positivity
    have k1 := mul_le_mul_of_nonneg_right h1 m0
    have k2 := mul_le_mul_of_nonneg_right h2 m0
    have e (t : ℝ) : t * (1 / (z * K)) * (z ^ 3 * K) = t * z ^ 2 := by field_simp
    have e' : (1 / z) ^ 3 * (z ^ 3 * K) = K := by field_simp
    rw [e, e'] at k1
    rw [e, e'] at k2
    exact ⟨k1, k2⟩
  have all (z : ℝ) (hz : |z| ≤ 1 / Real.sqrt T) :
      l * z ^ 2 ≤ X.speed z - X.speed 0 ∧ X.speed z - X.speed 0 ≤ u * z ^ 2 := by
    rcases lt_trichotomy z 0 with n | rfl | p
    · have := plus (-z) (neg_pos.2 n) (by rwa [← abs_of_neg n])
      rwa [neg_sq, Speed.speed_even] at this
    · simp
    · exact plus z p (by rwa [abs_of_pos p] at hz)
  refine ⟨all, fun y hy => ?_⟩
  have d0 : 0 ≤ X.d := Real.sqrt_nonneg _
  obtain ⟨h1, h2⟩ := all _ hy
  rw [X.physicalGap_scale]
  have g1 := mul_le_mul_of_nonneg_left h1 d0
  have g2 := mul_le_mul_of_nonneg_left h2 d0
  constructor <;> nlinarith

/-- E:mix-13 with the cube root of the cube bounds. -/
theorem fluctuationSupply.{v} : FluctuationSupply.{v} := by
  rintro ⟨_, _, s₁, -, -, -, hs⟩ ⟨c, D, s₂, hc, hD, -, hd⟩ ⟨l, u, T, hl, hlu, hT, h⟩
  have u0 : 0 < u := hl.trans_le hlu
  refine ⟨c * l ^ (1/3 : ℝ), max (c * l ^ (1/3 : ℝ)) (D * u ^ (1/3 : ℝ)), max T (max s₁ s₂),
    by positivity, le_max_left _ _, hT.trans (le_max_left _ _), fun S _ X s hsT => ?_⟩
  have h1 : T ≤ s := (le_max_left _ _).trans hsT
  have h2 : s₁ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hsT
  have h3 : s₂ ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hsT
  have s0 : 0 < s := (one_pos.trans_le hT).trans_le h1
  obtain ⟨A, hA, -⟩ := (hs S X s h2).1
  have A0 := hA.scale_pos
  obtain ⟨q1, q2⟩ := h S X s A h1 hA
  obtain ⟨m, d1, d2, d3⟩ := hd S X s A h3 hA
  have root : (A ^ 3) ^ (1/3 : ℝ) = A := by
    rw [← Real.rpow_natCast_mul A0.le]; norm_num
  have r1 := Real.rpow_le_rpow (by positivity) q1 (by norm_num : (0:ℝ) ≤ 1/3)
  have r2 := Real.rpow_le_rpow (by positivity) q2 (by norm_num : (0:ℝ) ≤ 1/3)
  rw [root, Real.mul_rpow hl.le s0.le] at r1
  rw [root, Real.mul_rpow u0.le s0.le] at r2
  refine ⟨m, ?_, d2, d3.trans ?_⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left r1 hc.le).trans d1
  · refine (mul_le_mul_of_nonneg_left r2 hD.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **The unit G5.** -/
theorem dyadicSupply.{v} : DyadicSupply.{v} :=
  ⟨dyadicCube, responseOrderSupply, cubeSupply, quadraticSupply, fluctuationSupply⟩

end TetrominoDeposition.Mix

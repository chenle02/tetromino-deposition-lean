/-
Le Chen. T:sh-order, Q3 (E3 of P:sh-equilibrium). The comparison of ages: across a cell of
size r where the speed bends by m r, the bonds of slope b at the ages T and z + T differ in
mean by at most C r, for every z. The probability of a failed test pays for the reach, and the
increments of the mean height telescope. The route is that of `Mix.uniformCellAges`. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Strict.AgeGap
public import TetrominoDeposition.Sh.Strict.StepTail
public import TetrominoDeposition.Ages.GradientAverageSum

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Strict

open Graphical Cell Speed Equilibrium

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {g : ℝ → ℝ}

lemma deep_exp (hN : Clocks P N) (T : Time) (i : ℤ) :
    Integrable (fun ω => Real.exp (2 * deep N T i ω)) P ∧
      ∫ ω, Real.exp (2 * deep N T i ω) ∂P ≤ Real.exp (24 * T) := by
  have hd := (Anchor.depth_bound hN .output (initialWindow T) i).2.2.2.2 2
  have hs : (span (initialWindow T) : ℝ) = T := by simp [span, initialWindow]
  rw [hs] at hd
  refine ⟨hd.1, hd.2.trans (Real.exp_le_exp.2 ?_)⟩
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h3 : Real.exp 2 ≤ 8 := by rw [h2]; nlinarith [Real.exp_pos 1]
  nlinarith [T.coe_nonneg]

lemma sq_le_exp (D : ℕ) : (2 * (D:ℝ) + 1)^2 ≤ 16 * Real.exp D := by
  have h := Real.add_one_le_exp ((D:ℝ)/2)
  have e : Real.exp (D:ℝ) = Real.exp ((D:ℝ)/2) * Real.exp ((D:ℝ)/2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h0 : (0:ℝ) ≤ D := Nat.cast_nonneg D
  rw [e]
  nlinarith

/-- The square of the reach on a small event. -/
lemma deep_sq (hN : Clocks P N) (T : Time) (i : ℤ) (E : Set Ω) :
    Integrable (fun ω => (2 * (deep N T i ω : ℝ) + 1)^2) P ∧
      ∫ ω in E, (2 * (deep N T i ω : ℝ) + 1)^2 ∂P ≤
        (50 * T + 1)^2 * P.real E + 16 * Real.exp (-T) := by
  obtain ⟨h1, h2⟩ := deep_exp hN T i
  have hm : AEMeasurable (fun ω => (deep N T i ω : ℝ)) P :=
    (Anchor.depth_bound hN .output (initialWindow T) i).2.2.1.aemeasurable
  have pt (ω : Ω) : (2 * (deep N T i ω : ℝ) + 1)^2 ≤
      (50 * T + 1)^2 + 16 * Real.exp (-(25 * T)) * Real.exp (2 * deep N T i ω) := by
    have p0 : 0 ≤ 16 * Real.exp (-(25 * (T:ℝ))) * Real.exp (2 * deep N T i ω) := by positivity
    have h0 : (0:ℝ) ≤ deep N T i ω := Nat.cast_nonneg _
    rcases le_total (deep N T i ω : ℝ) (25 * T) with h | h
    · have : (2 * (deep N T i ω : ℝ) + 1)^2 ≤ (50 * T + 1)^2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith
    · have k := sq_le_exp (deep N T i ω)
      have : Real.exp (deep N T i ω) ≤ Real.exp (-(25 * (T:ℝ))) * Real.exp (2 * deep N T i ω) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have := sq_nonneg (50 * (T:ℝ) + 1)
      linarith
  have i2 : Integrable (fun ω => (50 * (T:ℝ) + 1)^2 +
      16 * Real.exp (-(25 * T)) * Real.exp (2 * deep N T i ω)) P :=
    (integrable_const _).add (h1.const_mul _)
  have i1 : Integrable (fun ω => (2 * (deep N T i ω : ℝ) + 1)^2) P := by
    refine i2.mono' (((hm.const_mul 2).add_const 1).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pt ω
  refine ⟨i1, ?_⟩
  have k := setIntegral_mono (s := E) i1.integrableOn i2.integrableOn pt
  have e : ∫ ω in E, ((50 * (T:ℝ) + 1)^2 +
      16 * Real.exp (-(25 * T)) * Real.exp (2 * deep N T i ω)) ∂P =
      (50 * T + 1)^2 * P.real E +
        16 * Real.exp (-(25 * T)) * ∫ ω in E, Real.exp (2 * deep N T i ω) ∂P := by
    rw [integral_add (integrable_const _).integrableOn (h1.const_mul _).integrableOn,
      setIntegral_const, integral_const_mul, smul_eq_mul, mul_comm]
  have k2 : ∫ ω in E, Real.exp (2 * deep N T i ω) ∂P ≤ Real.exp (24 * T) :=
    (setIntegral_le_integral h1 (Eventually.of_forall fun _ => (Real.exp_pos _).le)).trans h2
  have k3 : 16 * Real.exp (-(25 * (T:ℝ))) * ∫ ω in E, Real.exp (2 * deep N T i ω) ∂P ≤
      16 * Real.exp (-T) := by
    refine (mul_le_mul_of_nonneg_left k2 (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  linarith

/-- The charge of a failure of polynomially small probability is bounded. -/
lemma charge_small (hN : Clocks P N) {H C₁ : ℝ} (hH : 0 ≤ H) {T : Time}
    (hT : 1 ≤ T) {M : ℕ} (hM : (M:ℝ) ≤ T) {E : Set Ω}
    (hP : P.real E ≤ C₁ * ((2 + (T:ℝ))^4)⁻¹) :
    Integrable (charge N H T M) P ∧ ∫ ω in E, charge N H T M ω ∂P ≤ H * (5202 * C₁ + 32) := by
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have i1 (i : ℕ) : Integrable (fun ω => (2 * (deep N T (i+1) ω : ℝ) + 1)^2 +
      (2 * (deep N T i ω : ℝ) + 1)^2) P := (deep_sq hN T (i+1) E).1.add (deep_sq hN T i E).1
  have i2 : Integrable (fun ω => ∑ i ∈ Finset.range M, ((2 * (deep N T (i+1) ω : ℝ) + 1)^2 +
      (2 * (deep N T i ω : ℝ) + 1)^2)) P := integrable_finsetSum _ fun i _ => i1 i
  refine ⟨i2.const_mul H, ?_⟩
  have e : ∫ ω in E, charge N H T M ω ∂P = H * ∑ i ∈ Finset.range M,
      ∫ ω in E, ((2 * (deep N T (i+1) ω : ℝ) + 1)^2 + (2 * (deep N T i ω : ℝ) + 1)^2) ∂P := by
    simp only [charge]
    rw [integral_const_mul]
    congr 1
    exact integral_finsetSum _ fun i _ => (i1 i).integrableOn
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hH
  let c := (50 * (T:ℝ) + 1)^2 * P.real E + 16 * Real.exp (-T)
  have one : ∀ i ∈ Finset.range M, ∫ ω in E, ((2 * (deep N T (i+1) ω : ℝ) + 1)^2 +
      (2 * (deep N T i ω : ℝ) + 1)^2) ∂P ≤ 2 * c := by
    intro i _
    have k : ∫ ω in E, ((2 * (deep N T (i+1) ω : ℝ) + 1)^2 +
      (2 * (deep N T i ω : ℝ) + 1)^2) ∂P = _ := integral_add
        (deep_sq hN T (i+1) E).1.integrableOn (deep_sq hN T i E).1.integrableOn
    rw [k]
    have := (deep_sq hN T (i+1) E).2
    have := (deep_sq hN T i E).2
    simp only [c]
    linarith
  refine (Finset.sum_le_card_nsmul _ _ _ one).trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  have c0 : 0 ≤ c := by positivity
  have k1 : (M:ℝ) * (2 * c) ≤ T * (2 * c) := mul_le_mul_of_nonneg_right hM (by linarith)
  have k2 : T * Real.exp (-T) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (T:ℝ)]
  have k3 : T * ((50 * (T:ℝ) + 1)^2 * P.real E) ≤ 2601 * C₁ := by
    have a1 : (50 * (T:ℝ) + 1)^2 ≤ 2601 * (2 + T)^2 := by nlinarith
    have a2 : (T:ℝ) ≤ (2 + T)^2 := by nlinarith
    have a3 : T * (50 * (T:ℝ) + 1)^2 ≤ (2+T)^2 * (2601 * (2 + T)^2) :=
      mul_le_mul a2 a1 (sq_nonneg _) (sq_nonneg _)
    calc _ = T * (50 * (T:ℝ) + 1)^2 * P.real E := by ring
      _ ≤ (2+T)^2 * (2601 * (2 + T)^2) * (C₁ * ((2 + (T:ℝ))^4)⁻¹) :=
          mul_le_mul a3 hP measureReal_nonneg (by positivity)
      _ = 2601 * C₁ := by
          have : (2 + (T:ℝ)) ≠ 0 := by positivity
          field_simp
  simp only [c] at k1 ⊢
  linarith

/-- A tolerance of order √(T log T) fails with probability at most C (2+T)^{-4}. -/
lemma far_power (hC : AnchorConcentration.{u}) (hg : SpeedIs.{u} g) {U : ℝ} (hU : 0 ≤ U) :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
        Clocks P N → ∀ T : Time, 1 ≤ T → ∀ v : ℝ, |v| ≤ U →
          T * g v - height P N v T ≤ C * √(T * Real.log (2 + (T:ℝ))) ∧
          ∀ κ : ℝ, A * √(T * Real.log (2 + (T:ℝ))) ≤ κ → ∀ i : ℤ,
            P.real (Far N g T κ v i) ≤ C * ((2 + (T:ℝ))^4)⁻¹ := by
  obtain ⟨C₀, c₀, hC₀, hc₀, H⟩ := hC U hU
  refine ⟨2 * C₀, 1 + 2 * C₀ + 8 / c₀, by positivity, ?_, ?_⟩
  · have : 0 < 8 / c₀ := by positivity
    linarith
  intro Ω _ P _ N hN T hT v hv
  set A := 1 + 2 * C₀ + 8 / c₀ with hA
  have h8 : 0 < 8 / c₀ := by positivity
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  set l := Real.log (2 + (T:ℝ)) with hl
  have l1 : 1 ≤ l := by
    rw [hl, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have l2 : l ≤ 1 + T := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 + (T:ℝ) by linarith)
    linarith
  set R := √(T * l) with hR
  have R0 : 0 ≤ R := Real.sqrt_nonneg _
  have R2 : R^2 = T * l := Real.sq_sqrt (by positivity)
  have R1 : l ≤ 2 * R := by
    have : l^2 ≤ (2*R)^2 := by rw [mul_pow, R2]; nlinarith
    exact le_of_sq_le_sq this (by positivity)
  have rr : √((1 + (T:ℝ)) * l) ≤ 2 * R := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, R2]
    nlinarith
  have eg : anchorSpeed P N v = g v := congrFun (hg Ω P N hN).1 v
  obtain ⟨-, b2, tail⟩ := H Ω P N hN v hv T
  rw [eg] at b2 tail
  refine ⟨?_, fun κ hκ i => ?_⟩
  · rw [height_mean scoreMaxima hN]
    refine b2.trans ?_
    have := mul_le_mul_of_nonneg_left rr hC₀.le
    linarith
  · have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ
    have k1 : C₀ * √((1 + (T:ℝ)) * l) ≤ κ := by
      have a1 := mul_le_mul_of_nonneg_left rr hC₀.le
      have a2 : 2 * C₀ * R ≤ A * R := mul_le_mul_of_nonneg_right (by linarith) R0
      linarith
    refine (tail i κ k1).trans ?_
    have A1 : 1 ≤ A := by linarith
    have hm : A / 2 * l ≤ min (κ^2 / (1 + (T:ℝ))) κ := by
      refine le_min ?_ ?_
      · rw [le_div_iff₀ (by positivity)]
        have a1 : (A*R)^2 ≤ κ^2 := pow_le_pow_left₀ (by positivity) hκ 2
        rw [mul_pow, R2] at a1
        have a2 : A * (T * l) ≤ A^2 * (T * l) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        have a3 : A * l * (1 + T) ≤ A * l * (2 * T) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      · have := mul_le_mul_of_nonneg_left R1 (show 0 ≤ A / 2 by linarith)
        linarith
    have h4 : 4 ≤ c₀ * (A / 2) := by
      have : c₀ * (8 / c₀) = 8 := by field_simp
      nlinarith
    have he : Real.exp (-(c₀ * min (κ^2 / (1 + (T:ℝ))) κ)) ≤ ((2 + (T:ℝ))^4)⁻¹ := by
      rw [← Real.exp_log (show 0 < ((2 + (T:ℝ))^4)⁻¹ by positivity), Real.log_inv, Real.log_pow,
        ← hl, Real.exp_le_exp]
      have a1 := mul_le_mul_of_nonneg_left hm hc₀.le
      have a2 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ l by linarith)
      push_cast
      linarith
    have := mul_le_mul_of_nonneg_left he hC₀.le
    have : 0 ≤ C₀ * ((2 + (T:ℝ))^4)⁻¹ := by positivity
    linarith

/-- **The comparison of ages at a cell.** -/
theorem age_bound (hC : AnchorConcentration.{u}) (hg : SpeedIs.{u} g) {U : ℝ} (hU : 0 ≤ U)
    {K : ℝ} (hK : 1 ≤ K) : ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
        Clocks P N → ∀ (b r m : ℝ) (T : Time), Kink g b r m K → |b| + 3*r ≤ U → 1 ≤ T →
          4 ≤ T * m → A * √(T * Real.log (2 + (T:ℝ))) ≤ T * r * m →
            ∀ z : Time, ageGap P N b z T ≤ C * r := by
  obtain ⟨C₁, A₁, hC₁, hA₁, H⟩ := far_power hC hg hU
  let H₁ := 4 * (g 0 + U) + 2 * U
  let Q := 8 * (2*K+1) + |H₁| * (5202 * (14 * C₁) + 32)
  have hQ : 0 < Q := by positivity
  refine ⟨32 * A₁, 4 * (4 * C₁ + 2 * Q), by positivity, by positivity, ?_⟩
  intro Ω _ P _ N hN b r m T hk hb hT hTm hsize z
  obtain ⟨hr, hm, -, low, -⟩ := id hk
  obtain ⟨-, -, hmean, -, -, -, lip, gpos⟩ := hg Ω P N hN
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hbU : |b| ≤ U := by linarith
  set R := √(T * Real.log (2 + (T:ℝ))) with hR
  set M' := T * r * m with hM'
  have hl : 1 ≤ Real.log (2 + (T:ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have R1 : 1 ≤ R := Real.one_le_sqrt.2 (by nlinarith)
  have RM : A₁ * R ≤ M' / 32 := by linarith
  have RM' : R ≤ M' := by nlinarith
  have M1 : 1 ≤ M' := R1.trans RM'
  set M := ⌊T * m / 2⌋₊ with hMdef
  have hMle : (M:ℝ) ≤ T * m / 2 := Nat.floor_le (by positivity)
  have hMlt : T * m / 2 < M + 1 := Nat.lt_floor_add_one _
  have hm2 : m ≤ 2 := by
    have a1 := (abs_le.1 (lip (b+2*r) (b+r))).2
    have a2 := (abs_le.1 (lip (b-2*r) (b-r))).2
    rw [show b+2*r-(b+r) = r by ring, abs_of_pos hr] at a1
    rw [show b-2*r-(b-r) = -r by ring, abs_neg, abs_of_pos hr] at a2
    exact le_of_mul_le_mul_right (show m * r ≤ 2 * r by linarith) hr
  have hMT : (M:ℝ) ≤ T := by nlinarith
  -- the failed tests
  let B : Set Ω := ⋃ j ∈ Finset.Icc (-3:ℤ) 3, ⋃ y ∈ ({0, (M:ℤ)} : Finset ℤ),
    Far N g T (T*r*m/32) (b+j*r) y
  have hband : ∀ j ∈ Finset.Icc (-3:ℤ) 3, |b+j*r| ≤ U := fun j hj => by
    have hj' : |(j:ℝ)| ≤ 3 := by
      have := abs_le.2 (Finset.mem_Icc.1 hj)
      exact_mod_cast this
    have a1 := abs_add_le b (j*r)
    rw [abs_mul, abs_of_pos hr] at a1
    have a2 := mul_le_mul_of_nonneg_right hj' hr.le
    linarith
  have hB : P.real B ≤ 14 * C₁ * ((2 + (T:ℝ))^4)⁻¹ := by
    have p0 : 0 ≤ C₁ * ((2 + (T:ℝ))^4)⁻¹ := by positivity
    have one : ∀ j ∈ Finset.Icc (-3:ℤ) 3, P.real (⋃ y ∈ ({0, (M:ℤ)} : Finset ℤ),
        Far N g T (T*r*m/32) (b+j*r) y) ≤ 2 * (C₁ * ((2 + (T:ℝ))^4)⁻¹) := by
      intro j hj
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun y _ =>
        (H Ω P N hN T hT _ (hband j hj)).2 _ RM y).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ p0
      exact_mod_cast Finset.card_le_two
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ one).trans (le_of_eq ?_)
    rw [show (Finset.Icc (-3:ℤ) 3).card = 7 by decide, nsmul_eq_mul]
    push_cast
    ring
  let E := toMeasurable P B
  have hE : MeasurableSet E := measurableSet_toMeasurable P B
  have hPE : P.real E ≤ 14 * C₁ * ((2 + (T:ℝ))^4)⁻¹ := by
    rw [measureReal_def, measure_toMeasurable]
    exact hB
  have h0 : 0 ≤ 4 * g b + 2 * |b| := by
    have := gpos b
    have := abs_nonneg b
    linarith
  have hH1 : 4 * g b + 2 * |b| ≤ |H₁| := by
    have := (abs_le.1 (lip b 0)).2
    rw [sub_zero] at this
    refine le_trans ?_ (le_abs_self _)
    simp only [H₁]
    linarith
  obtain ⟨c1, c2⟩ := charge_small hN h0 hT hMT hPE
  have c3 : (4 * g b + 2 * |b|) * (5202 * (14 * C₁) + 32) ≤ |H₁| * (5202 * (14 * C₁) + 32) :=
    mul_le_mul_of_nonneg_right hH1 (by positivity)
  have single (s : Time) : M * ageGap P N b s T ≤
      2 * (height P N b (s+T) - height P N b s - height P N b T) + Q * M' := by
    have k := gap_variation hg hN b s T M (d := 2 * ((2*K+1)*(T*r*m))) hE (by positivity) c1 (by
      filter_upwards [search_event hN] with ω hω hωE
      have hωB : ω ∉ B := fun h => hωE (subset_toMeasurable P B h)
      refine common_start hω.1 (lt_of_lt_of_le zero_lt_one hT) hMle hk fun j hj y hy => ?_
      exact near_of_not_far hω.1 fun h => hωB (mem_iUnion₂.2 ⟨j, hj, mem_iUnion₂.2 ⟨y, hy, h⟩⟩))
    have q1 : |H₁| * (5202 * (14 * C₁) + 32) ≤ |H₁| * (5202 * (14 * C₁) + 32) * M' :=
      le_mul_of_one_le_right (by positivity) M1
    have q2 : Q * M' = 8 * (2*K+1) * M' + |H₁| * (5202 * (14 * C₁) + 32) * M' := by
      simp only [Q]; ring
    rw [← hM'] at k
    linarith
  -- the increments telescope
  let h : ℝ → ℝ := fun s => height P N b s.toNNReal
  have avg := Ages.Diagram.gradient_average_sum (A := M * ageGap P N b z T) (B := Q * M')
    (p := z) (T := T) (v := g b) h z.coe_nonneg T.coe_nonneg
    (fun s hs => by
      have := hmean s.toNNReal b
      rw [Real.coe_toNNReal s hs] at this
      simp only [h]
      rw [height_mean scoreMaxima hN]
      exact this)
    (fun s hs => by
      have e1 : (T + s : ℝ).toNNReal = s.toNNReal + T := by
        rw [Real.toNNReal_add T.coe_nonneg hs, Real.toNNReal_coe, add_comm]
      have e2 : (z + s : ℝ).toNNReal = s.toNNReal + z := by
        rw [Real.toNNReal_add z.coe_nonneg hs, Real.toNNReal_coe, add_comm]
      have e3 : (T + (z + s) : ℝ).toNNReal = s.toNNReal + z + T := by
        rw [Real.toNNReal_add T.coe_nonneg (add_nonneg z.coe_nonneg hs), e2, Real.toNNReal_coe,
          add_comm]
      have t := mul_le_mul_of_nonneg_left (gap_triangle hg hN b s.toNNReal z T)
        (Nat.cast_nonneg (α := ℝ) M)
      have s1 := single (s.toNNReal + z)
      have s2 := single s.toNNReal
      simp only [h, e1, e2, e3, Real.toNNReal_coe]
      linarith)
  simp only [h, Real.toNNReal_coe] at avg
  have bias := (H Ω P N hN T hT b hbU).1
  have q3 : C₁ * R ≤ C₁ * M' := mul_le_mul_of_nonneg_left RM' hC₁.le
  have gap0 : 0 ≤ ageGap P N b z T := integral_nonneg fun _ => abs_nonneg _
  have low4 : T * m / 4 * ageGap P N b z T ≤ M * ageGap P N b z T :=
    mul_le_mul_of_nonneg_right (by linarith) gap0
  have fin : T * m / 4 * ageGap P N b z T ≤ T * m / 4 * (4 * (4 * C₁ + 2 * Q) * r) := by
    have : T * m / 4 * (4 * (4 * C₁ + 2 * Q) * r) = (4 * C₁ + 2 * Q) * M' := by
      rw [hM']; ring
    rw [this]
    linarith
  exact le_of_mul_le_mul_left fin (by positivity)

end TetrominoDeposition.Sh.Strict

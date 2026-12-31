/-
Le Chen. S1 stage 2 pure upper power ratio from the strict drop u(J s) <= θ u(s) for u(s) =
B(s)^2/s and antitonicity of u (from the sqrt ratio in PhysicalScaleProps). Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleTarget
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

namespace PhysicalScaleDrop

/-- The sqrt ratio B(t) / B(s) <= sqrt(t/s) makes u(s) = B(s)^2/s nonincreasing on (0, ∞). -/
lemma u_antitone_of_sqrt_ratio {B : ℝ → ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t)
    (hsqrt : ∀ s t : ℝ, 0 < s → s ≤ t → B t / B s ≤ Real.sqrt (t / s)) :
    ∀ s t : ℝ, 0 < s → s ≤ t → (B t) ^ 2 / t ≤ (B s) ^ 2 / s := by
  intro s t hs0 hst
  have ht0 : 0 < t := lt_of_lt_of_le hs0 hst
  have hBs : 0 < B s := hpos s hs0
  have hBt : 0 < B t := hpos t ht0
  have hsr := hsqrt s t hs0 hst
  have hsq := pow_le_pow_left₀ (div_nonneg hBt.le hBs.le) hsr 2
  rw [div_pow, Real.sq_sqrt (div_nonneg ht0.le hs0.le)] at hsq
  have h1 := (div_le_div_iff₀ (pow_pos hBs 2) hs0).mp hsq
  apply (div_le_div_iff₀ ht0 hs0).mpr
  nlinarith [h1]

/-- Iterated strict drop plus antitonicity of u gives an upper power ratio for B with
exponent b < 1/2. Only u antitonicity and the drop are used beyond positivity of B. -/
lemma upper_power_ratio_of_drop {B u : ℝ → ℝ}
    (hu : ∀ s : ℝ, u s = (B s) ^ 2 / s)
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t)
    (hu_anti : ∀ s t : ℝ, 0 < s → s ≤ t → u t ≤ u s)
    {J θ T : ℝ} (hJ : 1 < J) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hdrop : ∀ s : ℝ, T ≤ s → u (J * s) ≤ θ * u s) :
    ∃ b C T₀ : ℝ, 0 < b ∧ b < 1 / 2 ∧ 1 ≤ C ∧ 1 ≤ T₀ ∧
      ∀ s t : ℝ, T₀ ≤ s → s ≤ t → B t / B s ≤ C * (t / s) ^ b := by
  have hJ0 : 0 < J := by linarith
  have hlogJ : 0 < Real.log J := Real.log_pos hJ
  have hinvθ0 : (0 : ℝ) < 1 / θ := by positivity
  have hinvθ1 : (1 : ℝ) < 1 / θ := by
    apply (lt_div_iff₀ hθ0).mpr
    linarith
  have hloginv : 0 < Real.log (1 / θ) := Real.log_pos hinvθ1
  obtain ⟨δ, hδdef⟩ : ∃ d : ℝ, d = Real.log (1 / θ) / Real.log J := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact div_pos hloginv hlogJ
  have hJδ : J ^ δ = 1 / θ := by
    rw [Real.rpow_def_of_pos hJ0, hδdef]
    have hprod : Real.log J * (Real.log (1 / θ) / Real.log J) = Real.log (1 / θ) := by
      field_simp
    rw [hprod, Real.exp_log hinvθ0]
  obtain ⟨δ', hδ'def⟩ : ∃ d : ℝ, d = min δ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := by
    rw [hδ'def]
    exact lt_min hδ0 (by norm_num)
  have hδ'le : δ' ≤ δ := by rw [hδ'def]; exact min_le_left _ _
  have hδ'4 : δ' ≤ 1 / 4 := by rw [hδ'def]; exact min_le_right _ _
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = 1 / 2 - δ' / 2 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hbdef]; linarith
  have hb12 : b < 1 / 2 := by rw [hbdef]; linarith
  have hJδ' : J ^ δ' ≤ 1 / θ := by
    rw [← hJδ]
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hJ) hδ'le
  have hJδ'0 : (0 : ℝ) < J ^ δ' := Real.rpow_pos_of_pos hJ0 δ'
  have hJpow1 : ∀ m : ℕ, (1 : ℝ) ≤ J ^ m := fun m => one_le_pow₀ (le_of_lt hJ)
  obtain ⟨T₀, hT₀T, hT₀1⟩ : ∃ T₀ : ℝ, T ≤ T₀ ∧ 1 ≤ T₀ := ⟨max T 1, le_max_left _ _, le_max_right _ _⟩
  have hdrop' : ∀ s : ℝ, T₀ ≤ s → u (J * s) ≤ θ * u s :=
    fun s hs => hdrop s (le_trans hT₀T hs)
  have hiter : ∀ (m : ℕ) (s : ℝ), T₀ ≤ s → u (J ^ m * s) ≤ θ ^ m * u s := by
    intro m
    induction m with
    | zero => intro s hs; simp
    | succ m ih =>
      intro s hs
      have hJs : s ≤ J ^ m * s := by
        calc s = 1 * s := (one_mul s).symm
          _ ≤ J ^ m * s := mul_le_mul_of_nonneg_right (hJpow1 m) (by linarith)
      have hstep := hdrop' (J ^ m * s) (le_trans hs hJs)
      have hih := mul_le_mul_of_nonneg_left (ih s hs) hθ0.le
      have heq1 : J ^ (m + 1) * s = J * (J ^ m * s) := by
        rw [pow_succ]
        ring
      have heq2 : θ * (θ ^ m * u s) = θ ^ (m + 1) * u s := by
        rw [pow_succ]
        ring
      rw [heq1]
      linarith
  refine ⟨b, Real.sqrt (1 / θ), T₀, hb0, hb12, ?_, hT₀1, ?_⟩
  · have h1 : (1 : ℝ) ≤ 1 / θ := (one_le_div hθ0).mpr hθ1.le
    have hs := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at hs
  · intro s t hs ht
    have hs0 : 0 < s := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hT₀1) hs
    have ht0 : 0 < t := lt_of_lt_of_le hs0 ht
    have hBs : 0 < B s := hpos s hs0
    have hBt : 0 < B t := hpos t ht0
    have hts_pos : (0 : ℝ) < t / s := div_pos ht0 hs0
    have hex0 := (tendsto_pow_atTop_atTop_of_one_lt hJ).eventually_gt_atTop (t / s)
    have hex : ∃ k : ℕ, t / s < J ^ k := hex0.exists
    have hkne0 : Nat.find hex ≠ 0 := by
      intro h0
      have hspec := Nat.find_spec hex
      rw [h0, pow_zero] at hspec
      have h1div : (1 : ℝ) ≤ t / s := by
        apply (le_div_iff₀ hs0).mpr
        rw [one_mul]
        exact ht
      linarith
    obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hup_div : t / s < J ^ (n + 1) := by
      have hspec := Nat.find_spec hex
      rw [hn_eq] at hspec
      exact hspec
    have hlo_div : J ^ n ≤ t / s := by
      have hmin := Nat.find_min hex (show n < Nat.find hex by omega)
      exact le_of_not_gt hmin
    have hlo_mul : J ^ n * s ≤ t := (le_div_iff₀ hs0).mp hlo_div
    have hJns0 : 0 < J ^ n * s := mul_pos (pow_pos hJ0 n) hs0
    have hut_anti : u t ≤ u (J ^ n * s) := hu_anti (J ^ n * s) t hJns0 hlo_mul
    have hut_it := hiter n s hs
    have hut_le : u t ≤ θ ^ n * u s := le_trans hut_anti hut_it
    rw [hu t, hu s] at hut_le
    have hrpow_nonneg : (0 : ℝ) ≤ (t / s) ^ δ' := Real.rpow_nonneg hts_pos.le δ'
    have hrpow_pos : (0 : ℝ) < (t / s) ^ δ' := Real.rpow_pos_of_pos hts_pos δ'
    have hrp1 := Real.rpow_le_rpow hts_pos.le (le_of_lt hup_div) hδ'0.le
    have hrpow_J : ∀ m : ℕ, (J ^ m) ^ δ' = (J ^ δ') ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Real.mul_rpow (pow_nonneg hJ0.le m) hJ0.le, ih, pow_succ]
    rw [hrpow_J (n + 1)] at hrp1
    have hpowθ : (J ^ δ') ^ (n + 1) ≤ (1 / θ) ^ (n + 1) :=
      pow_le_pow_left₀ hJδ'0.le hJδ' (n + 1)
    have hpow_le : (t / s) ^ δ' ≤ (1 / θ) ^ (n + 1) := le_trans hrp1 hpowθ
    have hcancel : θ ^ n * (1 / θ) ^ n = (1 : ℝ) := by
      rw [← mul_pow]
      have hθmul : θ * (1 / θ) = 1 := by field_simp
      rw [hθmul, one_pow]
    have hθpow : θ ^ n * (t / s) ^ δ' ≤ 1 / θ := by
      have hm := mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hθ0.le n)
      have hEqR : θ ^ n * (1 / θ) ^ (n + 1) = 1 / θ := by
        calc θ ^ n * (1 / θ) ^ (n + 1) = (θ ^ n * (1 / θ) ^ n) * (1 / θ) := by
              rw [pow_succ]
              ring
          _ = 1 / θ := by rw [hcancel, one_mul]
      rw [hEqR] at hm
      exact hm
    have hm1 := mul_le_mul_of_nonneg_right hut_le ht0.le
    have hEqL : (B t) ^ 2 / t * t = (B t) ^ 2 := by field_simp
    have hEqR1 : θ ^ n * ((B s) ^ 2 / s) * t = θ ^ n * ((B s) ^ 2 * (t / s)) := by ring
    rw [hEqL, hEqR1] at hm1
    have hcalc : (B t) ^ 2 * (t / s) ^ δ' ≤ ((1 / θ) * (t / s)) * (B s) ^ 2 := by
      calc (B t) ^ 2 * (t / s) ^ δ' ≤ (θ ^ n * ((B s) ^ 2 * (t / s))) * (t / s) ^ δ' :=
            mul_le_mul_of_nonneg_right hm1 hrpow_nonneg
        _ = (θ ^ n * (t / s) ^ δ') * ((B s) ^ 2 * (t / s)) := by ring
        _ ≤ (1 / θ) * ((B s) ^ 2 * (t / s)) :=
            mul_le_mul_of_nonneg_right hθpow (by positivity)
        _ = ((1 / θ) * (t / s)) * (B s) ^ 2 := by ring
    have hBdiv_sq : (B t / B s) ^ 2 ≤ ((1 / θ) * (t / s)) / (t / s) ^ δ' := by
      rw [div_pow]
      exact (div_le_div_iff₀ (pow_pos hBs 2) hrpow_pos).mpr hcalc
    have hdiv : (t / s) / (t / s) ^ δ' = ((t / s) ^ b) ^ (2 : ℕ) := by
      apply (div_eq_iff (ne_of_gt hrpow_pos)).mpr
      have hBpow2 : ((t / s) ^ b) ^ (2 : ℕ) * (t / s) ^ δ' = (t / s) ^ (1 : ℝ) := by
        calc ((t / s) ^ b) ^ (2 : ℕ) * (t / s) ^ δ'
            = (t / s) ^ ((b + b) + δ') := by
              rw [pow_two, ← Real.rpow_add hts_pos, ← Real.rpow_add hts_pos]
          _ = (t / s) ^ (1 : ℝ) := by
              rw [show b + b + δ' = (1 : ℝ) by rw [hbdef]; ring]
      have hBpow2' : ((t / s) ^ b) ^ (2 : ℕ) * (t / s) ^ δ' = t / s := by
        rw [hBpow2, Real.rpow_one]
      exact hBpow2'.symm
    have hsq_rhs : ((1 / θ) * (t / s)) / (t / s) ^ δ' =
        (Real.sqrt (1 / θ) * (t / s) ^ b) ^ 2 := by
      calc ((1 / θ) * (t / s)) / (t / s) ^ δ' = (1 / θ) * ((t / s) / (t / s) ^ δ') := by ring
        _ = (1 / θ) * (((t / s) ^ b) ^ (2 : ℕ)) := by rw [hdiv]
        _ = (Real.sqrt (1 / θ) * (t / s) ^ b) ^ 2 := by rw [mul_pow, Real.sq_sqrt hinvθ0.le]
    have hsq : (B t / B s) ^ 2 ≤ (Real.sqrt (1 / θ) * (t / s) ^ b) ^ 2 :=
      le_trans hBdiv_sq (le_of_eq hsq_rhs)
    have hsqrt_le := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (div_nonneg hBt.le hBs.le),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hts_pos.le b))] at hsqrt_le
    exact hsqrt_le

end PhysicalScaleDrop

end TetrominoDeposition.Cell

module
public import TetrominoDeposition.Exchange.PriceIdentity.JumpSqBase

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical
namespace TetrominoDeposition.Exchange.PriceIdentity
open Graphical Cell PriceTable

lemma hinv_exp16_clean (eps : ℝ) : (1 / (2 * Real.exp (-16 * eps))) = Real.exp (16 * eps) / 2 := by
  have hne : (2 * Real.exp (-16 * eps)) ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  rw [one_div, mul_inv_cancel₀ hne]
  calc (1 : ℝ) = Real.exp (-16 * eps) * Real.exp (16 * eps) := by
        rw [← Real.exp_add]; norm_num
    _ = (2 * Real.exp (-16 * eps)) * (Real.exp (16 * eps) / 2) := by ring

lemma exp_prod3 (p q r : ℝ) : Real.exp p * Real.exp q * Real.exp r = Real.exp (p + q + r) := by
  rw [← Real.exp_add, ← Real.exp_add]

lemma piece_scaled_eq (K16 K24 eps : ℝ) :
    Real.exp (2 * eps) * (Real.exp (-16 * eps) / 2 * K16 +
        (1 / (2 * Real.exp (-16 * eps))) * (Real.exp (-24 * eps) * K24)) =
      (K16 / 2) * Real.exp (-14 * eps) + (K24 / 2) * Real.exp (-6 * eps) := by
  have h1 : Real.exp (2 * eps) * Real.exp (-16 * eps) = Real.exp (-14 * eps) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (2 * eps) * Real.exp (16 * eps) * Real.exp (-24 * eps) = Real.exp (-6 * eps) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [mul_add, hinv_exp16_clean eps]
  have e1 : Real.exp (2 * eps) * (Real.exp (-16 * eps) / 2 * K16) =
      (K16 / 2) * Real.exp (-14 * eps) := by
    calc Real.exp (2 * eps) * (Real.exp (-16 * eps) / 2 * K16)
        = (K16 / 2) * (Real.exp (2 * eps) * Real.exp (-16 * eps)) := by ring
      _ = (K16 / 2) * Real.exp (-14 * eps) := by rw [h1]
  have e2 : Real.exp (2 * eps) * ((Real.exp (16 * eps) / 2) * (Real.exp (-24 * eps) * K24)) =
      (K24 / 2) * Real.exp (-6 * eps) := by
    calc Real.exp (2 * eps) * ((Real.exp (16 * eps) / 2) * (Real.exp (-24 * eps) * K24))
        = (K24 / 2) * (Real.exp (2 * eps) * Real.exp (16 * eps) * Real.exp (-24 * eps)) := by ring
      _ = (K24 / 2) * Real.exp (-6 * eps) := by rw [h2]
  rw [e1, e2]

lemma eps_lower6 (y s : ℤ) : (-(1/2 : ℝ)) ≤ (|(y : ℝ) - (s : ℝ)| - 2) / 4 := by
  have h := abs_nonneg ((y : ℝ) - (s : ℝ))
  linarith

lemma exp_neg14_le (y s : ℤ) :
    Real.exp (-14 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4)) ≤
      Real.exp 6 * Real.exp (-2 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [eps_lower6 y s]

lemma exp_neg6_le (y s : ℤ) :
    Real.exp (-6 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4)) ≤
      Real.exp 2 * Real.exp (-2 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [eps_lower6 y s]

lemma exp_neg2_form (y s : ℤ) :
    Real.exp (-2 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4)) =
      Real.exp 1 * Real.exp (-(1/2 : ℝ) * |(y : ℝ) - (s : ℝ)|) := by
  rw [← Real.exp_add]
  congr 1
  ring

def boxBReal {Ω : Type*} (N : Ω → Counts) (B : Ω → Bits) (hor : Time) (y s : ℤ) (ω : Ω) : ℝ :=
  {ω | (|(y : ℝ) - (s : ℝ)| - 2) / 4 ≤
      (scoreDepth (N ω) s (initialWindow hor) .output : ℝ)}.indicator
    (fun ω => l0Val (N ω) (B ω) hor y) ω

lemma boxBReal_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Counts} {B : Ω → Bits} (hg : ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω))
    (hor : Time) (y s : ℤ) : ∀ᵐ ω ∂P, 0 ≤ boxBReal N B hor y s ω := by
  filter_upwards [hg] with ω hω
  unfold boxBReal Set.indicator
  split_ifs
  · exact l0Val_nonneg (b := B ω) hω.1 hω.2 hor y
  · exact le_rfl

lemma boxBReal_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} (hMC : MarkedClocks α P N B)
    (hor : Time) (y s : ℤ) : AEMeasurable (boxBReal N B hor y s) P := by
  have hx_ae : AEMeasurable (fun ω => l0Val (N ω) (B ω) hor y) P := by
    have h := lineScore_ae (cell_inputs hMC) y (initialWindow hor) .output 0
    simpa only [l0Val, Function.comp_apply] using h
  have hDs_ae : AEMeasurable (fun ω => (scoreDepth (N ω) s (initialWindow hor) .output : ℝ)) P := by
    have h1 := (full_depth hMC.1 s (initialWindow hor) .output).2.1
    exact (by fun_prop : Measurable (fun n : ℕ => (n : ℝ))).comp_aemeasurable h1
  have hA_nm : NullMeasurableSet {ω | (|(y : ℝ) - (s : ℝ)| - 2) / 4 ≤
      (scoreDepth (N ω) s (initialWindow hor) .output : ℝ)} P :=
    nullMeasurableSet_le measurable_const.aemeasurable hDs_ae
  exact (aemeasurable_indicator_iff₀ hA_nm).mpr hx_ae.restrict

lemma boxTerm_eq_ofReal_boxBReal {Ω : Type*} (N : Ω → Counts) (B : Ω → Bits) (hor : Time)
    (y s : ℤ) (ω : Ω) :
    boxTerm N B hor y s ω = ENNReal.ofReal (boxBReal N B hor y s ω) := by
  unfold boxTerm boxBReal Set.indicator
  split_ifs <;> simp

lemma boxSq_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω))
    (hor : Time) (y s : ℤ) :
    (∫⁻ ω, ENNReal.ofReal (boxBReal N B hor y s ω ^ 2) ∂P) ≤
      ENNReal.ofReal (Real.exp (-16 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4)) / 2 * envKθ hor 16 +
        (1 / (2 * Real.exp (-16 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4)))) *
          (Real.exp (-24 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4)) * envKθ hor 24)) := by
  classical
  set eps : ℝ := (|(y : ℝ) - (s : ℝ)| - 2) / 4 with heps
  let A : Set Ω := {ω | eps ≤ (scoreDepth (N ω) s (initialWindow hor) .output : ℝ)}
  have hu : AEMeasurable (fun ω => l0Val (N ω) (B ω) hor y ^ 2) P := by
    have hx_ae : AEMeasurable (fun ω => l0Val (N ω) (B ω) hor y) P := by
      have h := lineScore_ae (cell_inputs hMC) y (initialWindow hor) .output 0
      simpa only [l0Val, Function.comp_apply] using h
    exact (by fun_prop : Measurable (fun r : ℝ => r ^ 2)).comp_aemeasurable hx_ae
  have hu0 : ∀ᵐ ω ∂P, ω ∈ A → 0 ≤ l0Val (N ω) (B ω) hor y ^ 2 :=
    Filter.Eventually.of_forall (fun ω _ => sq_nonneg _)
  have hv : AEMeasurable (fun ω => Real.exp (24 * (scoreDepth (N ω) s (initialWindow hor) .output : ℝ) - 24 * eps)) P := by
    have hDs_ae : AEMeasurable (fun ω => (scoreDepth (N ω) s (initialWindow hor) .output : ℝ)) P := by
      have h1 := (full_depth hMC.1 s (initialWindow hor) .output).2.1
      exact (by fun_prop : Measurable (fun n : ℕ => (n : ℝ))).comp_aemeasurable h1
    have hsub : AEMeasurable (fun ω => 24 * (scoreDepth (N ω) s (initialWindow hor) .output : ℝ) - 24 * eps) P := by
      exact (by fun_prop : Measurable (fun r : ℝ => 24 * r - 24 * eps)).comp_aemeasurable hDs_ae
    exact Real.measurable_exp.comp_aemeasurable hsub
  have hA_nm : NullMeasurableSet A P :=
    nullMeasurableSet_le measurable_const.aemeasurable (by
      have h1 := (full_depth hMC.1 s (initialWindow hor) .output).2.1
      exact (by fun_prop : Measurable (fun n : ℕ => (n : ℝ))).comp_aemeasurable h1)
  have hv1 : ∀ᵐ ω ∂P, ω ∈ A → (1 : ℝ) ≤ Real.exp (24 * (scoreDepth (N ω) s (initialWindow hor) .output : ℝ) - 24 * eps) := by
    apply Filter.Eventually.of_forall
    intro ω hωA
    have hm : eps ≤ (scoreDepth (N ω) s (initialWindow hor) .output : ℝ) := hωA
    have h0 : (0 : ℝ) ≤ 24 * (scoreDepth (N ω) s (initialWindow hor) .output : ℝ) - 24 * eps := by linarith
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ _ := Real.exp_le_exp.mpr h0
  have hB1 : (0 : ℝ) ≤ envKθ hor 16 := by
    unfold envKθ; exact (Real.exp_pos _).le
  have hB2 : (0 : ℝ) ≤ Real.exp (-24 * eps) * envKθ hor 24 := by
    have hk : (0 : ℝ) ≤ envKθ hor 24 := by unfold envKθ; exact (Real.exp_pos _).le
    exact mul_nonneg (Real.exp_pos _).le hk
  have hlu := l0Val4_lintegral_le hMC hg hor y
  have hlv := expShift_lintegral_le hMC hor s 24 eps
  have hy := ind_lintegral_of_young (A := A) (u := fun ω => l0Val (N ω) (B ω) hor y ^ 2)
    (v := fun ω => Real.exp (24 * (scoreDepth (N ω) s (initialWindow hor) .output : ℝ) - 24 * eps))
    hA_nm hu hv hu0 hv1 hB1 hB2 hlu hlv (Real.exp (-16 * eps)) (Real.exp_pos _)
  have hAeq : A.indicator (fun ω => ENNReal.ofReal (l0Val (N ω) (B ω) hor y ^ 2)) =
      (fun ω => ENNReal.ofReal (boxBReal N B hor y s ω ^ 2)) := by
    funext ω
    by_cases hmem : ω ∈ A
    · rw [Set.indicator_of_mem hmem]
      have hb : boxBReal N B hor y s ω = l0Val (N ω) (B ω) hor y := by
        unfold boxBReal Set.indicator
        rw [ite_eq_left (show ω ∈ {ω | (|(y : ℝ) - (s : ℝ)| - 2) / 4 ≤
          (scoreDepth (N ω) s (initialWindow hor) .output : ℝ)} from hmem)]
      rw [hb]
    · rw [Set.indicator_of_notMem hmem]
      have hb : boxBReal N B hor y s ω = 0 := by
        unfold boxBReal Set.indicator
        rw [ite_eq_right (show ω ∉ {ω | (|(y : ℝ) - (s : ℝ)| - 2) / 4 ≤
          (scoreDepth (N ω) s (initialWindow hor) .output : ℝ)} from hmem)]
      rw [hb]; simp
  rw [hAeq] at hy
  simpa only [heps, A] using hy


lemma rpow_sqrt_sq (x : ℝ≥0∞) : (x ^ (1/2 : ℝ)) ^ (2:ℕ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

lemma sum_sq_le_card_mul_sq_enn {ι : Type*} (s : Finset ι) (x : ι → ℝ≥0∞)
    (hx : ∀ i ∈ s, x i ≠ ⊤) :
    (∑ i ∈ s, x i) ^ (2:ℕ) ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, (x i) ^ (2:ℕ) := by
  have hx0 : ∀ i ∈ s, 0 ≤ (x i).toReal := fun i _ => ENNReal.toReal_nonneg
  have hreal : (∑ i ∈ s, (x i).toReal) ^ (2:ℕ) ≤
      ((s.card : ℝ)) * ∑ i ∈ s, ((x i).toReal) ^ (2:ℕ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => (x i).toReal) (fun _ => (1:ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    simpa [mul_comm] using hcs
  have hL : ((∑ i ∈ s, x i) ^ (2:ℕ)) =
      ENNReal.ofReal ((∑ i ∈ s, (x i).toReal) ^ (2:ℕ)) := by
    have hsum : (∑ i ∈ s, x i) = ENNReal.ofReal (∑ i ∈ s, (x i).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg hx0]
      apply Finset.sum_congr rfl
      intro i hi
      exact (ENNReal.ofReal_toReal (hx i hi)).symm
    rw [hsum, pow_two, pow_two, ENNReal.ofReal_mul (Finset.sum_nonneg hx0)]
  have hR : ((s.card : ℝ≥0∞) * ∑ i ∈ s, (x i) ^ (2:ℕ)) =
      ENNReal.ofReal ((s.card : ℝ) * ∑ i ∈ s, ((x i).toReal) ^ (2:ℕ)) := by
    have hc : ((s.card : ℝ≥0∞)) = ENNReal.ofReal (s.card : ℝ) := by simp
    have hsq : ∀ i ∈ s, (x i) ^ (2:ℕ) = ENNReal.ofReal (((x i).toReal) ^ (2:ℕ)) := by
      intro i hi
      conv_lhs => rw [← ENNReal.ofReal_toReal (hx i hi)]
      rw [pow_two, pow_two, ENNReal.ofReal_mul (hx0 i hi)]
    rw [hc, Finset.sum_congr rfl hsq,
      ← ENNReal.ofReal_sum_of_nonneg (fun i hi => sq_nonneg _),
      ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [hL, hR]
  exact ENNReal.ofReal_le_ofReal hreal

lemma aemeasurable_boxTSq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} (hMC : MarkedClocks α P N B)
    (hor : Time) (s : ℤ) : AEMeasurable (fun ω => (∑' y : ℤ, boxTerm N B hor y s ω) ^ (2:ℕ)) P := by
  have h1 : AEMeasurable (fun ω => ∑' y : ℤ, boxTerm N B hor y s ω) P :=
    AEMeasurable.tsum (fun y => boxTerm_ae hMC hor y s)
  exact (by fun_prop : Measurable (fun r : ℝ≥0∞ => r ^ (2:ℕ))).comp_aemeasurable h1

lemma aemeasurable_boxTSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} (hMC : MarkedClocks α P N B)
    (hor : Time) (s : ℤ) : AEMeasurable (fun ω => ∑' y : ℤ, boxTerm N B hor y s ω) P :=
  AEMeasurable.tsum (fun y => boxTerm_ae hMC hor y s)

def wSq (s : ℤ) (y : ℤ) : ℝ := Real.exp (-2 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4))

lemma wSq_pos (s y : ℤ) : 0 < wSq s y := Real.exp_pos _

def qHalfInvB : ℝ≥0∞ :=
  2 * ((1 - (ENNReal.ofReal (Real.exp (-(1/2 : ℝ)))) : ℝ≥0∞)⁻¹)

def WSqB : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp 1) * qHalfInvB

lemma WSqB_ne_top : WSqB ≠ ⊤ := by
  have hq : (ENNReal.ofReal (Real.exp (-(1/2 : ℝ)))) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hsub : (1 - (ENNReal.ofReal (Real.exp (-(1/2 : ℝ)))) : ℝ≥0∞) ≠ 0 := by
    rw [ne_eq, tsub_eq_zero_iff_le]
    exact not_le_of_gt hq
  have hinv : (((1 - (ENNReal.ofReal (Real.exp (-(1/2 : ℝ)))) : ℝ≥0∞))⁻¹) ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr hsub
  have hqb : qHalfInvB ≠ ⊤ := ENNReal.mul_ne_top (by simp) hinv
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hqb

lemma wSq_lintegral_tsum_le (s : ℤ) :
    (∑' y : ℤ, ENNReal.ofReal (wSq s y)) ≤ WSqB := by
  have heq : ∀ y : ℤ, wSq s y = Real.exp 1 * Real.exp (-(1/2 : ℝ) * |(y : ℝ) - (s : ℝ)|) := by
    intro y
    exact exp_neg2_form y s
  simp_rw [heq]
  unfold WSqB qHalfInvB
  exact tsum_ofReal_exp_rate_le (1/2) (Real.exp 1) (by norm_num) (Real.exp_pos 1).le s

lemma wSq_inv (s y : ℤ) : (wSq s y)⁻¹ = Real.exp (2 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4)) := by
  unfold wSq
  rw [← Real.exp_neg]
  congr 1
  ring

lemma f_term_sq_eq (x : ℝ) (s y : ℤ) (hx : 0 ≤ x) :
    (ENNReal.ofReal (x / Real.sqrt (wSq s y))) ^ (2:ℕ) =
      ENNReal.ofReal (x ^ 2 * (wSq s y)⁻¹) := by
  have hw := (wSq_pos s y).le
  have hsw : (0 : ℝ) ≤ Real.sqrt (wSq s y) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (wSq s y) ^ 2 = wSq s y := Real.sq_sqrt hw
  have hsne : Real.sqrt (wSq s y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (wSq_pos s y))
  rw [pow_two, ← ENNReal.ofReal_mul (div_nonneg hx hsw)]
  congr 1
  have hr : (x / Real.sqrt (wSq s y)) * (x / Real.sqrt (wSq s y)) = x ^ 2 / (Real.sqrt (wSq s y)) ^ 2 := by
    ring
  rw [hr, hs2, div_eq_mul_inv]

lemma g_term_sq_eq (s y : ℤ) :
    (ENNReal.ofReal (Real.sqrt (wSq s y))) ^ (2:ℕ) = ENNReal.ofReal (wSq s y) := by
  have hw := (wSq_pos s y).le
  have hsw : (0 : ℝ) ≤ Real.sqrt (wSq s y) := Real.sqrt_nonneg _
  rw [pow_two, ← ENNReal.ofReal_mul hsw, Real.mul_self_sqrt hw]

lemma sSqBox_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω))
    (hor : Time) (s : ℤ) :
    (∫⁻ ω, (∑' y : ℤ, boxTerm N B hor y s ω) ^ (2:ℕ) ∂P) ≤
      WSqB * (ENNReal.ofReal ((envKθ hor 16 / 2 * Real.exp 6 + envKθ hor 24 / 2 * Real.exp 2) * Real.exp 1) * qHalfInvB) := by
  classical
  have hK16 : (0 : ℝ) ≤ envKθ hor 16 := by unfold envKθ; exact (Real.exp_pos _).le
  have hK24 : (0 : ℝ) ≤ envKθ hor 24 := by unfold envKθ; exact (Real.exp_pos _).le
  have hCtot : (0 : ℝ) ≤ envKθ hor 16 / 2 * Real.exp 6 + envKθ hor 24 / 2 * Real.exp 2 := by
    positivity
  have hpt : ∀ᵐ ω ∂P, (∑' y : ℤ, boxTerm N B hor y s ω) ^ (2:ℕ) ≤
      WSqB * ∑' y : ℤ, ENNReal.ofReal (boxBReal N B hor y s ω ^ 2 * (wSq s y)⁻¹) := by
    filter_upwards [hg] with ω hω
    set f : ℤ → ℝ≥0∞ := fun y => ENNReal.ofReal (boxBReal N B hor y s ω / Real.sqrt (wSq s y)) with hfdef
    set g : ℤ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.sqrt (wSq s y)) with hgdef
    have hfg_eq : (∑' y : ℤ, f y * g y) = ∑' y : ℤ, boxTerm N B hor y s ω := by
      apply tsum_congr
      intro y
      have hx0 : 0 ≤ boxBReal N B hor y s ω := by
        unfold boxBReal Set.indicator
        split_ifs
        · exact l0Val_nonneg (b := B ω) hω.1 hω.2 hor y
        · exact le_rfl
      rw [hfdef, hgdef]
      simp only
      rw [← ENNReal.ofReal_mul (div_nonneg hx0 (Real.sqrt_nonneg _)),
        boxTerm_eq_ofReal_boxBReal]
      congr 1
      exact div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr (wSq_pos s y)))
    have hf_sq : ∀ y, f y ^ (2:ℕ) = ENNReal.ofReal (boxBReal N B hor y s ω ^ 2 * (wSq s y)⁻¹) := by
      intro y
      have hx0 : 0 ≤ boxBReal N B hor y s ω := by
        unfold boxBReal Set.indicator
        split_ifs
        · exact l0Val_nonneg (b := B ω) hω.1 hω.2 hor y
        · exact le_rfl
      rw [hfdef]
      simp only
      exact f_term_sq_eq _ s y hx0
    have hg_sq : ∀ y, g y ^ (2:ℕ) = ENNReal.ofReal (wSq s y) := fun y => g_term_sq_eq s y
    have hho : (∑' y : ℤ, f y * g y) ≤
        (∑' y : ℤ, f y ^ (2:ℕ)) ^ (1/2 : ℝ) * (∑' y : ℤ, g y ^ (2:ℕ)) ^ (1/2 : ℝ) := tsum_hoelder2
    calc (∑' y : ℤ, boxTerm N B hor y s ω) ^ (2:ℕ)
        = (∑' y : ℤ, f y * g y) ^ (2:ℕ) := by rw [hfg_eq]
      _ ≤ ((∑' y : ℤ, f y ^ (2:ℕ)) ^ (1/2 : ℝ) * (∑' y : ℤ, g y ^ (2:ℕ)) ^ (1/2 : ℝ)) ^ (2:ℕ) := by
          gcongr
      _ = (∑' y : ℤ, f y ^ (2:ℕ)) * (∑' y : ℤ, g y ^ (2:ℕ)) := by
          rw [mul_pow, rpow_sqrt_sq, rpow_sqrt_sq]
      _ = (∑' y : ℤ, ENNReal.ofReal (boxBReal N B hor y s ω ^ 2 * (wSq s y)⁻¹)) *
            (∑' y : ℤ, ENNReal.ofReal (wSq s y)) := by
          simp_rw [hf_sq, hg_sq]
      _ ≤ WSqB * ∑' y : ℤ, ENNReal.ofReal (boxBReal N B hor y s ω ^ 2 * (wSq s y)⁻¹) := by
          rw [mul_comm WSqB]
          exact mul_le_mul_of_nonneg_left (wSq_lintegral_tsum_le s) bot_le
  have hinner_ae : ∀ y : ℤ, AEMeasurable
      (fun ω => ENNReal.ofReal (boxBReal N B hor y s ω ^ 2 * (wSq s y)⁻¹)) P := by
    intro y
    have hx2 : AEMeasurable (fun ω => boxBReal N B hor y s ω ^ 2) P :=
      (by fun_prop : Measurable (fun r : ℝ => r ^ 2)).comp_aemeasurable (boxBReal_ae hMC hor y s)
    have hm : AEMeasurable (fun ω => boxBReal N B hor y s ω ^ 2 * (wSq s y)⁻¹) P :=
      (by fun_prop : Measurable (fun r : ℝ => r * (wSq s y)⁻¹)).comp_aemeasurable hx2
    exact ENNReal.measurable_ofReal.comp_aemeasurable hm
  have htsum_ae : AEMeasurable
      (fun ω => ∑' y : ℤ, ENNReal.ofReal (boxBReal N B hor y s ω ^ 2 * (wSq s y)⁻¹)) P :=
    AEMeasurable.tsum hinner_ae
  calc (∫⁻ ω, (∑' y : ℤ, boxTerm N B hor y s ω) ^ (2:ℕ) ∂P)
      ≤ ∫⁻ ω, WSqB * (∑' y : ℤ, ENNReal.ofReal (boxBReal N B hor y s ω ^ 2 * (wSq s y)⁻¹)) ∂P :=
        lintegral_mono_ae hpt
    _ = WSqB * (∫⁻ ω, ∑' y : ℤ, ENNReal.ofReal (boxBReal N B hor y s ω ^ 2 * (wSq s y)⁻¹) ∂P) :=
        lintegral_const_mul'' _ htsum_ae
    _ = WSqB * ∑' y : ℤ, (∫⁻ ω, ENNReal.ofReal (boxBReal N B hor y s ω ^ 2 * (wSq s y)⁻¹) ∂P) := by
        rw [lintegral_tsum hinner_ae]
    _ ≤ WSqB * ∑' y : ℤ, ENNReal.ofReal (((envKθ hor 16 / 2 * Real.exp 6 + envKθ hor 24 / 2 * Real.exp 2) *
          Real.exp 1) * Real.exp (-(1/2 : ℝ) * |(y : ℝ) - (s : ℝ)|)) := by
        apply mul_le_mul_of_nonneg_left _ bot_le
        apply tsum_le_tsum
        intro y
        dsimp only
        have hsq_am : AEMeasurable (fun ω => ENNReal.ofReal (boxBReal N B hor y s ω ^ 2)) P :=
          ENNReal.measurable_ofReal.comp_aemeasurable
            ((by fun_prop : Measurable (fun r : ℝ => r ^ 2)).comp_aemeasurable (boxBReal_ae hMC hor y s))
        have heq : (fun ω => ENNReal.ofReal (boxBReal N B hor y s ω ^ 2 * (wSq s y)⁻¹)) =
            (fun ω => ENNReal.ofReal ((wSq s y)⁻¹) * ENNReal.ofReal (boxBReal N B hor y s ω ^ 2)) := by
          funext ω
          rw [← ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr (wSq_pos s y))), mul_comm]
        rw [heq, lintegral_const_mul'' _ hsq_am, wSq_inv]
        calc ENNReal.ofReal (Real.exp (2 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4))) *
              (∫⁻ ω, ENNReal.ofReal (boxBReal N B hor y s ω ^ 2) ∂P)
            ≤ ENNReal.ofReal (Real.exp (2 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4))) *
              ENNReal.ofReal (Real.exp (-16 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4)) / 2 * envKθ hor 16 +
                (1 / (2 * Real.exp (-16 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4)))) *
                  (Real.exp (-24 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4)) * envKθ hor 24)) :=
              mul_le_mul_of_nonneg_left (boxSq_lintegral_le hMC hg hor y s) bot_le
          _ = ENNReal.ofReal ((envKθ hor 16 / 2) * Real.exp (-14 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4)) +
                (envKθ hor 24 / 2) * Real.exp (-6 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4))) := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, piece_scaled_eq]
          _ ≤ ENNReal.ofReal ((envKθ hor 16 / 2 * Real.exp 6 + envKθ hor 24 / 2 * Real.exp 2) *
                Real.exp (-2 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4))) := by
              apply ENNReal.ofReal_le_ofReal
              have h1 := mul_le_mul_of_nonneg_left (exp_neg14_le y s) (show (0:ℝ) ≤ envKθ hor 16 / 2 by positivity)
              have h2 := mul_le_mul_of_nonneg_left (exp_neg6_le y s) (show (0:ℝ) ≤ envKθ hor 24 / 2 by positivity)
              calc envKθ hor 16 / 2 * Real.exp (-14 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4)) +
                    envKθ hor 24 / 2 * Real.exp (-6 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4))
                  ≤ (envKθ hor 16 / 2) * (Real.exp 6 * Real.exp (-2 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4))) +
                    (envKθ hor 24 / 2) * (Real.exp 2 * Real.exp (-2 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4))) := add_le_add h1 h2
                _ = (envKθ hor 16 / 2 * Real.exp 6 + envKθ hor 24 / 2 * Real.exp 2) *
                    Real.exp (-2 * ((|(y : ℝ) - (s : ℝ)| - 2) / 4)) := by ring
          _ = ENNReal.ofReal (((envKθ hor 16 / 2 * Real.exp 6 + envKθ hor 24 / 2 * Real.exp 2) *
                Real.exp 1) * Real.exp (-(1/2 : ℝ) * |(y : ℝ) - (s : ℝ)|)) := by
              congr 1
              rw [exp_neg2_form]
              ring
    _ ≤ WSqB * (ENNReal.ofReal ((envKθ hor 16 / 2 * Real.exp 6 + envKθ hor 24 / 2 * Real.exp 2) * Real.exp 1) * qHalfInvB) := by
        apply mul_le_mul_of_nonneg_left _ bot_le
        unfold qHalfInvB
        exact tsum_ofReal_exp_rate_le (1/2)
          ((envKθ hor 16 / 2 * Real.exp 6 + envKθ hor 24 / 2 * Real.exp 2) * Real.exp 1)
          (by norm_num) (mul_nonneg hCtot (Real.exp_pos 1).le) s

lemma qHalfInvB_ne_top : qHalfInvB ≠ ⊤ := by
  have hq : (ENNReal.ofReal (Real.exp (-(1/2 : ℝ)))) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hsub : (1 - (ENNReal.ofReal (Real.exp (-(1/2 : ℝ)))) : ℝ≥0∞) ≠ 0 := by
    rw [ne_eq, tsub_eq_zero_iff_le]
    exact not_le_of_gt hq
  exact ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.mpr hsub)

def sSqBound (hor : Time) : ℝ≥0∞ :=
  WSqB * (ENNReal.ofReal ((envKθ hor 16 / 2 * Real.exp 6 + envKθ hor 24 / 2 * Real.exp 2) * Real.exp 1) * qHalfInvB)

lemma sSqBound_ne_top (hor : Time) : sSqBound hor ≠ ⊤ := by
  unfold sSqBound
  exact ENNReal.mul_ne_top WSqB_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top qHalfInvB_ne_top)

lemma sSqBox_lintegral_le' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω))
    (hor : Time) (s : ℤ) :
    (∫⁻ ω, (∑' y : ℤ, boxTerm N B hor y s ω) ^ (2:ℕ) ∂P) ≤ sSqBound hor :=
  sSqBox_lintegral_le hMC hg hor s

lemma boxTSum_lintegral_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω))
    (hor : Time) (s : ℤ) :
    (∫⁻ ω, ∑' y : ℤ, boxTerm N B hor y s ω ∂P) ≠ ⊤ := by
  have hlin1 : (∫⁻ ω, ∑' y : ℤ, boxTerm N B hor y s ω ∂P) =
      ∑' y : ℤ, (∫⁻ ω, boxTerm N B hor y s ω ∂P) :=
    lintegral_tsum (fun y => boxTerm_ae hMC hor y s)
  rw [hlin1]
  have hterm : ∀ y : ℤ, (∫⁻ ω, boxTerm N B hor y s ω ∂P) ≤
      ENNReal.ofReal ((envK hor * Real.exp 2) * Real.exp (-|(y : ℝ) - (s : ℝ)|)) :=
    fun y => boxTerm_lintegral_le hMC hg hor y s
  have h2 := tsum_le_tsum hterm
  have hC : (0 : ℝ) ≤ envK hor * Real.exp 2 := by
    have hk : (0 : ℝ) ≤ envK hor := (Real.exp_pos _).le
    exact mul_nonneg hk (Real.exp_pos 2).le
  have h3 := h2.trans (tsum_ofReal_exp_le (envK hor * Real.exp 2) hC s)
  have hBne : (ENNReal.ofReal (envK hor * Real.exp 2) * (2 * (1 - (ENNReal.ofReal (Real.exp (-1)) : ℝ≥0∞))⁻¹)) ≠ ⊤ := by
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    apply ENNReal.mul_ne_top (by simp)
    apply ENNReal.inv_ne_top.mpr
    rw [ne_eq, tsub_eq_zero_iff_le]
    exact not_le_of_gt qpos_lt_one
  intro htop
  rw [htop] at h3
  exact hBne (le_antisymm le_top h3)

def boxSqB (hor : Time) (Srefs : Finset ℤ) : ℝ≥0∞ :=
  (Srefs.card : ℝ≥0∞) * ((Srefs.card : ℝ≥0∞) * sSqBound hor)

lemma boxSqB_ne_top (hor : Time) (Srefs : Finset ℤ) : boxSqB hor Srefs ≠ ⊤ := by
  unfold boxSqB
  exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) (sSqBound_ne_top hor))

lemma aemeasurable_finsetSum_enn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : Finset ℤ) {f : ℤ → Ω → ℝ≥0∞} (hf : ∀ s ∈ T, AEMeasurable (f s) μ) :
    AEMeasurable (fun ω => ∑ s ∈ T, f s ω) μ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h0 : AEMeasurable (fun _ : Ω => (0 : ℝ≥0∞)) μ := aemeasurable_const
    exact h0.congr (Filter.Eventually.of_forall (fun ω => by simp))
  | insert a t ha ih =>
    have hadd := (hf a (Finset.mem_insert_self a t)).add (ih (fun s hs => hf s (Finset.mem_insert_of_mem hs)))
    apply AEMeasurable.congr hadd
    filter_upwards [] with ω
    simp [Finset.sum_insert ha]

lemma box_sq_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω))
    (hor : Time) (Srefs : Finset ℤ) (Fbox : Counts → Finset ℤ)
    (hFmem : ∀ n, good n → ∀ y ∈ Fbox n, ∃ s ∈ Srefs,
      |(y : ℝ) - (s : ℝ)| ≤ 4 * (scoreDepth n s (initialWindow hor) .output : ℝ) + 2) :
    (∫⁻ ω, ENNReal.ofReal ((∑ y ∈ Fbox (N ω), l0Val (N ω) (B ω) hor y) ^ 2) ∂P) ≤
      boxSqB hor Srefs := by
  classical
  have hTfin : ∀ s : ℤ, (∫⁻ ω, ∑' y : ℤ, boxTerm N B hor y s ω ∂P) ≠ ⊤ :=
    fun s => boxTSum_lintegral_ne_top hMC hg hor s
  have hTlt : ∀ᵐ ω ∂P, ∀ s : ℤ, (∑' y : ℤ, boxTerm N B hor y s ω) < ⊤ := by
    apply ae_all_iff.mpr
    intro s
    have hTm := aemeasurable_boxTSum hMC hor s
    have hmk : ∀ᵐ ω ∂P, (hTm.mk (fun ω => ∑' y : ℤ, boxTerm N B hor y s ω)) ω < ⊤ :=
      ae_lt_top hTm.measurable_mk (by
        rw [lintegral_congr_ae hTm.ae_eq_mk.symm]
        exact hTfin s)
    filter_upwards [hmk, hTm.ae_eq_mk] with ω h1 h2
    rw [h2]
    exact h1
  have hpoint : ∀ᵐ ω ∂P, ENNReal.ofReal (∑ y ∈ Fbox (N ω), l0Val (N ω) (B ω) hor y) ≤
      ∑ s ∈ Srefs, ∑' y : ℤ, boxTerm N B hor y s ω := by
    filter_upwards [hg] with ω hω
    rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => l0Val_nonneg (b := B ω) hω.1 hω.2 hor y)]
    calc (∑ y ∈ Fbox (N ω), ENNReal.ofReal (l0Val (N ω) (B ω) hor y))
        ≤ ∑ y ∈ Fbox (N ω), ∑ s ∈ Srefs, boxTerm N B hor y s ω := by
          apply Finset.sum_le_sum
          intro y hy
          obtain ⟨s0, hs0S, hs0d⟩ := hFmem (N ω) hω.1 y hy
          have hA : (|(y : ℝ) - (s0 : ℝ)| - 2) / 4 ≤
              (scoreDepth (N ω) s0 (initialWindow hor) .output : ℝ) := by linarith
          have hTval : boxTerm N B hor y s0 ω = ENNReal.ofReal (l0Val (N ω) (B ω) hor y) := by
            unfold boxTerm
            rw [Set.indicator_of_mem hA]
          have hle := Finset.single_le_sum (s := Srefs)
            (f := fun s => boxTerm N B hor y s ω)
            (fun s _ => boxTerm_nonneg N B hor y s ω) hs0S
          rw [hTval] at hle
          exact hle
      _ = ∑ s ∈ Srefs, ∑ y ∈ Fbox (N ω), boxTerm N B hor y s ω := Finset.sum_comm
      _ ≤ ∑ s ∈ Srefs, ∑' y : ℤ, boxTerm N B hor y s ω := by
          apply Finset.sum_le_sum
          intro s _
          exact fin_sum_le_tsum_enn (fun y => boxTerm N B hor y s ω) (Fbox (N ω))
  have hpt2 : ∀ᵐ ω ∂P, ENNReal.ofReal ((∑ y ∈ Fbox (N ω), l0Val (N ω) (B ω) hor y) ^ 2) ≤
      (Srefs.card : ℝ≥0∞) * ∑ s ∈ Srefs, (∑' y : ℤ, boxTerm N B hor y s ω) ^ (2:ℕ) := by
    filter_upwards [hpoint, hTlt, hg] with ω h1 h2 hω
    have hS0 : 0 ≤ ∑ y ∈ Fbox (N ω), l0Val (N ω) (B ω) hor y :=
      Finset.sum_nonneg (fun y _ => l0Val_nonneg (b := B ω) hω.1 hω.2 hor y)
    calc ENNReal.ofReal ((∑ y ∈ Fbox (N ω), l0Val (N ω) (B ω) hor y) ^ 2)
        = (ENNReal.ofReal (∑ y ∈ Fbox (N ω), l0Val (N ω) (B ω) hor y)) ^ (2:ℕ) := by
          rw [pow_two, pow_two, ENNReal.ofReal_mul hS0]
      _ ≤ (∑ s ∈ Srefs, ∑' y : ℤ, boxTerm N B hor y s ω) ^ (2:ℕ) := by gcongr
      _ ≤ (Srefs.card : ℝ≥0∞) * ∑ s ∈ Srefs, (∑' y : ℤ, boxTerm N B hor y s ω) ^ (2:ℕ) := by
          apply sum_sq_le_card_mul_sq_enn
          intro s _
          exact ne_of_lt (h2 s)
  calc (∫⁻ ω, ENNReal.ofReal ((∑ y ∈ Fbox (N ω), l0Val (N ω) (B ω) hor y) ^ 2) ∂P)
      ≤ ∫⁻ ω, (Srefs.card : ℝ≥0∞) * (∑ s ∈ Srefs, (∑' y : ℤ, boxTerm N B hor y s ω) ^ (2:ℕ)) ∂P :=
        lintegral_mono_ae hpt2
    _ = (Srefs.card : ℝ≥0∞) * (∫⁻ ω, ∑ s ∈ Srefs, (∑' y : ℤ, boxTerm N B hor y s ω) ^ (2:ℕ) ∂P) :=
        lintegral_const_mul'' _ (aemeasurable_finsetSum_enn Srefs (fun s _ => aemeasurable_boxTSq hMC hor s))
    _ = (Srefs.card : ℝ≥0∞) * (∑ s ∈ Srefs, ∫⁻ ω, (∑' y : ℤ, boxTerm N B hor y s ω) ^ (2:ℕ) ∂P) := by
        congr 1
        rw [lintegral_finsetSum' Srefs (fun s _ => aemeasurable_boxTSq hMC hor s)]
    _ ≤ (Srefs.card : ℝ≥0∞) * (∑ _s ∈ Srefs, sSqBound hor) := by
        apply mul_le_mul_of_nonneg_left _ bot_le
        apply Finset.sum_le_sum
        intro s _
        exact sSqBox_lintegral_le' hMC hg hor s
    _ = boxSqB hor Srefs := by
        simp [boxSqB, Finset.sum_const, nsmul_eq_mul]


def boxRefs (l : Ordered.Offers) : Finset ℤ :=
  (Finset.univ.image (fun k : Fin l.size => l.site k)) ∪ {l.j}

def bxRefs (l : Ordered.Offers) (a : ℤ) : Finset ℤ :=
  boxRefs l ∪ {a}

lemma scoreDepth_real_nonneg (n : Counts) (hor : Time) (s : ℤ) :
    (0 : ℝ) ≤ (scoreDepth n s (initialWindow hor) .output : ℝ) := by positivity

lemma siteBoxRad_real (n : Counts) (hor : Time) (s : ℤ) :
    ((siteBoxRad n hor s : ℤ) : ℝ) = 4 * (scoreDepth n s (initialWindow hor) .output : ℝ) := by
  unfold siteBoxRad
  push_cast
  ring

lemma abs_sub_cast_le_of_int {w s R : ℤ} (h : |w - s| ≤ R) :
    |(w : ℝ) - (s : ℝ)| ≤ (R : ℝ) := by
  have h1 : (w : ℝ) - (s : ℝ) ≤ (R : ℝ) := by
    have := (abs_le.mp h).2
    exact_mod_cast this
  have h2 : -((R : ℝ)) ≤ (w : ℝ) - (s : ℝ) := by
    have := (abs_le.mp h).1
    have hm : (-R : ℤ) ≤ w - s := by linarith
    have hm' : ((-R : ℤ) : ℝ) ≤ (w - s : ℤ) := by exact_mod_cast hm
    push_cast at hm'
    linarith
  rw [abs_le]
  constructor <;> linarith

lemma winBoxAll_dist {n : Counts} (hor : Time) (l : Ordered.Offers) {w : ℤ}
    (hw : w ∈ winBoxAll n hor l) :
    ∃ s ∈ boxRefs l, |(w : ℝ) - (s : ℝ)| ≤ 4 * (scoreDepth n s (initialWindow hor) .output : ℝ) := by
  classical
  unfold winBoxAll at hw
  rcases Finset.mem_union.mp hw with hA | hJ
  · unfold winBoxA at hA
    rw [Finset.mem_biUnion] at hA
    obtain ⟨k, _, hk⟩ := hA
    rw [Finset.mem_Icc] at hk
    refine ⟨l.site k, ?_, ?_⟩
    · unfold boxRefs
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    · have habs : |w - l.site k| ≤ siteBoxRad n hor (l.site k) := abs_le.mpr ⟨by omega, by omega⟩
      have hR := abs_sub_cast_le_of_int habs
      rw [siteBoxRad_real] at hR
      exact hR
  · unfold winBoxJ at hJ
    rw [Finset.mem_Icc] at hJ
    refine ⟨l.j, ?_, ?_⟩
    · unfold boxRefs
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · have habs : |w - l.j| ≤ siteBoxRad n hor l.j := abs_le.mpr ⟨by omega, by omega⟩
      have hR := abs_sub_cast_le_of_int habs
      rw [siteBoxRad_real] at hR
      exact hR

lemma gConeBox_dist {n : Counts} (hor : Time) (l : Ordered.Offers) {y : ℤ}
    (hy : y ∈ gConeBox n hor l) :
    ∃ s ∈ boxRefs l, |(y : ℝ) - (s : ℝ)| ≤ 4 * (scoreDepth n s (initialWindow hor) .output : ℝ) + 1 := by
  classical
  unfold gConeBox at hy
  rcases Finset.mem_union.mp hy with hy1 | hy2
  · obtain ⟨s, hsS, hs⟩ := winBoxAll_dist hor l hy1
    exact ⟨s, hsS, by linarith⟩
  · rw [Finset.mem_image] at hy2
    obtain ⟨z, hz, hzy⟩ := hy2
    obtain ⟨s, hsS, hs⟩ := winBoxAll_dist hor l hz
    refine ⟨s, hsS, ?_⟩
    have hyeq : y = z - 1 := by simpa using hzy.symm
    rw [hyeq]
    have hcast : ((z - 1 : ℤ) : ℝ) = (z : ℝ) - 1 := by push_cast; ring
    rw [hcast]
    rw [abs_le] at hs ⊢
    constructor <;> linarith

lemma bxG_fmem (hor : Time) (l : Ordered.Offers) :
    ∀ n : Counts, good n → ∀ y ∈ bxG n hor l, ∃ s ∈ boxRefs l,
      |(y : ℝ) - (s : ℝ)| ≤ 4 * (scoreDepth n s (initialWindow hor) .output : ℝ) + 2 := by
  classical
  intro n hn y hy
  unfold bxG at hy
  rcases Finset.mem_union.mp hy with hy1 | hy2
  · obtain ⟨s, hsS, hs⟩ := gConeBox_dist hor l hy1
    exact ⟨s, hsS, by linarith⟩
  · rw [Finset.mem_image] at hy2
    obtain ⟨z, hz, hzy⟩ := hy2
    obtain ⟨s, hsS, hs⟩ := gConeBox_dist hor l hz
    refine ⟨s, hsS, ?_⟩
    have hyeq : y = z - 1 := by simpa using hzy.symm
    rw [hyeq]
    have hcast : ((z - 1 : ℤ) : ℝ) = (z : ℝ) - 1 := by push_cast; ring
    rw [hcast]
    rw [abs_le] at hs ⊢
    constructor <;> linarith

lemma bS_dist {n : Counts} (hor : Time) (l : Ordered.Offers) (a : ℤ) {y : ℤ}
    (hy : y ∈ gConeBox n hor l ∪ ({a - 1, a, a + 1} : Finset ℤ)) :
    ∃ s ∈ bxRefs l a, |(y : ℝ) - (s : ℝ)| ≤ 4 * (scoreDepth n s (initialWindow hor) .output : ℝ) + 1 := by
  classical
  rcases Finset.mem_union.mp hy with hy1 | hy2
  · obtain ⟨s, hsS, hs⟩ := gConeBox_dist hor l hy1
    refine ⟨s, Finset.mem_union_left _ hsS, hs⟩
  · have hya : y = a - 1 ∨ y = a ∨ y = a + 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
      exact hy2
    refine ⟨a, Finset.mem_union_right _ (Finset.mem_singleton_self _), ?_⟩
    have hd0 := scoreDepth_real_nonneg n hor a
    rw [abs_le]
    rcases hya with h | h | h <;> rw [h] <;> push_cast <;> constructor <;> linarith

lemma bxGL_fmem (hor : Time) (l : Ordered.Offers) (a : ℤ) :
    ∀ n : Counts, good n → ∀ y ∈ bxGL n hor l a, ∃ s ∈ bxRefs l a,
      |(y : ℝ) - (s : ℝ)| ≤ 4 * (scoreDepth n s (initialWindow hor) .output : ℝ) + 2 := by
  classical
  intro n hn y hy
  unfold bxGL at hy
  rcases Finset.mem_union.mp hy with hy1 | hy2
  · obtain ⟨s, hsS, hs⟩ := bS_dist hor l a hy1
    exact ⟨s, hsS, by linarith⟩
  · rw [Finset.mem_image] at hy2
    obtain ⟨z, hz, hzy⟩ := hy2
    obtain ⟨s, hsS, hs⟩ := bS_dist hor l a hz
    refine ⟨s, hsS, ?_⟩
    have hyeq : y = z - 1 := by simpa using hzy.symm
    rw [hyeq]
    have hcast : ((z - 1 : ℤ) : ℝ) = (z : ℝ) - 1 := by push_cast; ring
    rw [hcast]
    rw [abs_le] at hs ⊢
    constructor <;> linarith

end TetrominoDeposition.Exchange.PriceIdentity

/-
Le Chen. Finite expectation bounds for sums of l0Val over random cone boxes.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.JumpEnv

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma inner_young_delta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} {B : Ω → Bits} {α : unitInterval}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω))
    (hor : Time) (δ : ℝ) (y s0 : ℤ) :
    (∫⁻ ω, ({ω | (|(y : ℝ) - (s0 : ℝ)| - δ) / 4 ≤
        (scoreDepth (N ω) s0 (initialWindow hor) .output : ℝ)}.indicator
      (fun ω => ENNReal.ofReal (l0Val (N ω) (B ω) hor y))) ω ∂P) ≤
      ENNReal.ofReal ((envK hor * Real.exp δ) * Real.exp (-|(y : ℝ) - (s0 : ℝ)|)) := by
  classical
  set eps : ℝ := (|(y : ℝ) - (s0 : ℝ)| - δ) / 4 with heps
  set α : ℝ := Real.exp (-4 * eps) with hαdef
  have hαpos : 0 < α := Real.exp_pos _
  have hαne : α ≠ 0 := ne_of_gt hαpos
  set A : Set Ω := {ω | eps ≤ (scoreDepth (N ω) s0 (initialWindow hor) .output : ℝ)} with hAdef
  have hDs_ae : AEMeasurable (fun ω => (scoreDepth (N ω) s0 (initialWindow hor) .output : ℝ)) P := by
    have h1 := (full_depth hMC.1 s0 (initialWindow hor) .output).2.1
    exact (by fun_prop : Measurable (fun n : ℕ => (n : ℝ))).comp_aemeasurable h1
  have hA_nm : NullMeasurableSet A P :=
    nullMeasurableSet_le measurable_const.aemeasurable hDs_ae
  have hx_ae : AEMeasurable (fun ω => l0Val (N ω) (B ω) hor y) P := by
    have h := lineScore_ae (cell_inputs hMC) y (initialWindow hor) .output 0
    simpa only [l0Val, Function.comp_apply] using h
  have hx2_ae : AEMeasurable (fun ω => l0Val (N ω) (B ω) hor y ^ 2) P :=
    (by fun_prop : Measurable (fun r : ℝ => r ^ 2)).comp_aemeasurable hx_ae
  have hax2_ae : AEMeasurable (fun ω => (α/2) * l0Val (N ω) (B ω) hor y ^ 2) P :=
    (by fun_prop : Measurable (fun r : ℝ => (α/2) * r ^ 2)).comp_aemeasurable hx_ae
  have hDy := eps8_bound hMC hor y
  have hDs := eps8_bound hMC hor s0
  have hbound_x2 : ∀ᵐ ω ∂P, l0Val (N ω) (B ω) hor y ^ 2 ≤
      Real.exp (8 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ)) := by
    filter_upwards [hg] with ω hω
    have hx0 : 0 ≤ l0Val (N ω) (B ω) hor y := l0Val_nonneg (b := B ω) hω.1 hω.2 hor y
    unfold l0Val at hx0
    have hxu := score_bound (b := marks (B ω)) (z := y) (w := initialWindow hor)
      (side := .output) (u := 0) hω.1 hω.2
    simp only [abs_zero, add_zero, mul_one] at hxu
    have hD0 : (0 : ℝ) ≤ (scoreDepth (N ω) y (initialWindow hor) .output : ℝ) := by positivity
    have hsq : (4 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ)) ^ 2 ≤
        Real.exp (2 * (4 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ))) :=
      sq_le_exp_two_mul (by positivity)
    rw [show 2 * (4 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ)) =
      8 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ) by ring] at hsq
    unfold l0Val
    nlinarith
  have hx2_lint : (∫⁻ ω, ENNReal.ofReal (l0Val (N ω) (B ω) hor y ^ 2) ∂P) ≤
      ENNReal.ofReal (envK hor) := by
    have h1 : (∫⁻ ω, ENNReal.ofReal (l0Val (N ω) (B ω) hor y ^ 2) ∂P) ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (8 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ))) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hbound_x2] with ω hω
      exact ENNReal.ofReal_le_ofReal hω
    exact h1.trans hDy.2.2
  set b2 : Ω → ℝ := fun ω => Real.exp (8 * (scoreDepth (N ω) s0 (initialWindow hor) .output : ℝ) - 8 * eps) with hb2def
  have hb2_eq : b2 = fun ω => Real.exp (-8 * eps) *
      Real.exp (8 * (scoreDepth (N ω) s0 (initialWindow hor) .output : ℝ)) := by
    funext ω
    simp only [b2]
    rw [← Real.exp_add]
    congr 1
    ring
  have hb2_ae : AEMeasurable b2 P := by
    rw [hb2def]
    exact (by fun_prop : Measurable (fun r : ℝ => Real.exp (8 * r - 8 * eps))).comp_aemeasurable hDs_ae
  have hb2_ofreal_ae : AEMeasurable (fun ω => ENNReal.ofReal (b2 ω)) P := ENNReal.measurable_ofReal.comp_aemeasurable hb2_ae
  have hb2_int : Integrable b2 P := by
    rw [hb2_eq]
    exact hDs.1.const_mul _
  have hb2_lint : (∫⁻ ω, ENNReal.ofReal (b2 ω) ∂P) ≤
      ENNReal.ofReal (Real.exp (-8 * eps) * envK hor) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hb2_int
      (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    rw [hb2_eq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hDs.2.1 (Real.exp_pos _).le
  have hHnn1 : ∀ ω, (0 : ℝ) ≤ (α/2) * l0Val (N ω) (B ω) hor y ^ 2 :=
    fun ω => mul_nonneg (by positivity) (sq_nonneg _)
  have hHnn2 : ∀ ω, (0 : ℝ) ≤ (1 / (2 * α)) * b2 ω :=
    fun ω => mul_nonneg (by positivity) (Real.exp_pos _).le
  have hT_le : ∀ᵐ ω ∂P, A.indicator (fun ω => ENNReal.ofReal (l0Val (N ω) (B ω) hor y)) ω ≤
      ENNReal.ofReal ((α/2) * l0Val (N ω) (B ω) hor y ^ 2 + (1 / (2 * α)) * b2 ω) := by
    filter_upwards [hg] with ω hω
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem hωA]
      apply ENNReal.ofReal_le_ofReal
      have hyoung : l0Val (N ω) (B ω) hor y ≤
          (α/2) * l0Val (N ω) (B ω) hor y ^ 2 + (1 / (2 * α)) := young_real hαpos
      have hAeps : eps ≤ (scoreDepth (N ω) s0 (initialWindow hor) .output : ℝ) := hωA
      have hb2ge : (1 : ℝ) ≤ b2 ω := by
        rw [hb2def]
        dsimp only
        apply Real.one_le_exp
        linarith
      have hcoef : (0 : ℝ) ≤ 1 / (2 * α) := by positivity
      nlinarith
    · rw [Set.indicator_of_notMem hωA]
      exact bot_le
  have hcalc : (∫⁻ ω, ENNReal.ofReal ((α/2) * l0Val (N ω) (B ω) hor y ^ 2 + (1 / (2 * α)) * b2 ω) ∂P) ≤
      ENNReal.ofReal ((envK hor * Real.exp δ) * Real.exp (-|(y : ℝ) - (s0 : ℝ)|)) := by
    have hof_add : ∀ ω, ENNReal.ofReal ((α/2) * l0Val (N ω) (B ω) hor y ^ 2 + (1 / (2 * α)) * b2 ω) =
        ENNReal.ofReal ((α/2) * l0Val (N ω) (B ω) hor y ^ 2) +
          ENNReal.ofReal ((1 / (2 * α)) * b2 ω) :=
      fun ω => ENNReal.ofReal_add (hHnn1 ω) (hHnn2 ω)
    simp_rw [hof_add]
    rw [lintegral_add_left' (f := fun ω => ENNReal.ofReal ((α/2) * l0Val (N ω) (B ω) hor y ^ 2)) (ENNReal.measurable_ofReal.comp_aemeasurable hax2_ae)]
    have h1 : (∫⁻ ω, ENNReal.ofReal ((α/2) * l0Val (N ω) (B ω) hor y ^ 2) ∂P) ≤
        ENNReal.ofReal ((α/2) * envK hor) := by
      have hof : ∀ ω, ENNReal.ofReal ((α/2) * l0Val (N ω) (B ω) hor y ^ 2) =
          ENNReal.ofReal (α/2) * ENNReal.ofReal (l0Val (N ω) (B ω) hor y ^ 2) :=
        fun ω => ENNReal.ofReal_mul (by positivity)
      simp_rw [hof]
      rw [lintegral_const_mul'' _ (f := fun ω => ENNReal.ofReal (l0Val (N ω) (B ω) hor y ^ 2)) (ENNReal.measurable_ofReal.comp_aemeasurable hx2_ae)]
      calc ENNReal.ofReal (α / 2) * (∫⁻ ω, ENNReal.ofReal (l0Val (N ω) (B ω) hor y ^ 2) ∂P)
          ≤ ENNReal.ofReal (α / 2) * ENNReal.ofReal (envK hor) := mul_le_mul_of_nonneg_left hx2_lint (by positivity)
        _ = ENNReal.ofReal ((α / 2) * envK hor) := (ENNReal.ofReal_mul (by positivity)).symm
    have h2 : (∫⁻ ω, ENNReal.ofReal ((1 / (2 * α)) * b2 ω) ∂P) ≤
        ENNReal.ofReal ((1 / (2 * α)) * (Real.exp (-8 * eps) * envK hor)) := by
      have hof : ∀ ω, ENNReal.ofReal ((1 / (2 * α)) * b2 ω) =
          ENNReal.ofReal (1 / (2 * α)) * ENNReal.ofReal (b2 ω) :=
        fun ω => ENNReal.ofReal_mul (by positivity)
      simp_rw [hof]
      rw [lintegral_const_mul'' _ (f := fun ω => ENNReal.ofReal (b2 ω)) (hb2_ofreal_ae)]
      calc ENNReal.ofReal (1 / (2 * α)) * (∫⁻ ω, ENNReal.ofReal (b2 ω) ∂P)
          ≤ ENNReal.ofReal (1 / (2 * α)) * ENNReal.ofReal (Real.exp (-8 * eps) * envK hor) := mul_le_mul_of_nonneg_left hb2_lint (by positivity)
        _ = ENNReal.ofReal ((1 / (2 * α)) * (Real.exp (-8 * eps) * envK hor)) := (ENNReal.ofReal_mul (by positivity)).symm
    have heq_add : ENNReal.ofReal ((α / 2) * envK hor) +
        ENNReal.ofReal ((1 / (2 * α)) * (Real.exp (-8 * eps) * envK hor)) =
        ENNReal.ofReal ((α / 2) * envK hor + (1 / (2 * α)) * (Real.exp (-8 * eps) * envK hor)) := by
      have hK : (0:ℝ) ≤ envK hor := le_of_lt (Real.exp_pos _)
      have hα0 := hαpos.le
      rw [ENNReal.ofReal_add]
      · positivity
      · positivity
    have hα2 : α * α = Real.exp (-8 * eps) := by
      rw [hαdef, ← Real.exp_add]
      congr 1
      ring
    have h1coef : (1 / (2 * α)) * Real.exp (-8 * eps) = α / 2 := by
      apply mul_left_cancel₀ (show (2 * α) ≠ 0 by positivity)
      have hL : (2 * α) * ((1 / (2 * α)) * Real.exp (-8 * eps)) = Real.exp (-8 * eps) := by field_simp
      rw [hL, ← hα2]
      ring
    have hαexp : α = Real.exp δ * Real.exp (-|(y : ℝ) - (s0 : ℝ)|) := by
      rw [hαdef, ← Real.exp_add]
      congr 1
      rw [heps]
      ring
    have hexpeq : (envK hor * Real.exp δ) * Real.exp (-|(y : ℝ) - (s0 : ℝ)|) =
        (α / 2) * envK hor + (1 / (2 * α)) * (Real.exp (-8 * eps) * envK hor) := by
      have hrearr : (1 / (2 * α)) * (Real.exp (-8 * eps) * envK hor) = α / 2 * envK hor := by
        rw [← mul_assoc, h1coef]
      rw [hrearr, hαexp]
      ring
    refine (add_le_add h1 h2).trans ?_
    rw [heq_add, ← hexpeq]
  have hmono := lintegral_mono_ae hT_le
  have hind : A.indicator (fun ω => ENNReal.ofReal (l0Val (N ω) (B ω) hor y)) =
      (fun ω => A.indicator (fun ω => ENNReal.ofReal (l0Val (N ω) (B ω) hor y)) ω) := rfl
  exact hmono.trans hcalc

lemma qpow_znat_le {q : ℝ≥0∞} (hq : q < 1) :
    (∑' z : ℤ, q ^ z.natAbs) ≤ 2 * (1 - q)⁻¹ := by
  classical
  have hq1 : q ≤ 1 := hq.le
  have hsub : (1 - q : ℝ≥0∞) ≠ 0 := by
    rw [ne_eq, tsub_eq_zero_iff_le]
    exact not_le_of_gt hq
  have hgeo : (∑' n : ℕ, q ^ n) = (1 - q)⁻¹ := ENNReal.tsum_geometric q
  have hle_nat : ∀ T : Finset ℕ, ∑ n ∈ T, q ^ n ≤ (1 - q)⁻¹ := by
    intro T
    rw [← hgeo, tsum_eq_iSup_sum]
    exact le_iSup (fun U : Finset ℕ => ∑ n ∈ U, q ^ n) T
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  have hpos : ∑ z ∈ S.filter (fun z => 0 ≤ z), q ^ z.natAbs ≤ (1 - q)⁻¹ := by
    have him := Finset.sum_image (f := fun n : ℕ => q ^ n) (g := fun z : ℤ => z.natAbs)
      (s := S.filter (fun z => 0 ≤ z)) (by
        intro a ha b hb heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
        omega)
    rw [show (∑ z ∈ S.filter (fun z => 0 ≤ z), q ^ z.natAbs) =
      ∑ n ∈ (S.filter (fun z => 0 ≤ z)).image (fun z : ℤ => z.natAbs), q ^ n from him.symm]
    exact hle_nat _
  have hneg : ∑ z ∈ S.filter (fun z => ¬ 0 ≤ z), q ^ z.natAbs ≤ (1 - q)⁻¹ := by
    have hre : (∑ z ∈ S.filter (fun z => ¬ 0 ≤ z), q ^ z.natAbs) =
        ∑ z ∈ S.filter (fun z => ¬ 0 ≤ z), q ^ ((z.natAbs - 1) + 1) := by
      apply Finset.sum_congr rfl
      intro z hz
      simp only [Finset.mem_filter] at hz
      have hz' : 1 ≤ z.natAbs := by omega
      rw [Nat.sub_add_cancel hz']
    rw [hre]
    have him := Finset.sum_image (f := fun n : ℕ => q ^ (n + 1)) (g := fun z : ℤ => z.natAbs - 1)
      (s := S.filter (fun z => ¬ 0 ≤ z)) (by
        intro a ha b hb heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
        have ha' : 1 ≤ a.natAbs := by omega
        have hb' : 1 ≤ b.natAbs := by omega
        omega)
    rw [← him]
    have hstep : ∑ n ∈ (S.filter (fun z => ¬ 0 ≤ z)).image (fun z : ℤ => z.natAbs - 1), q ^ (n + 1) ≤
        ∑ n ∈ (S.filter (fun z => ¬ 0 ≤ z)).image (fun z : ℤ => z.natAbs - 1), q ^ n := by
      apply Finset.sum_le_sum
      intro n _
      rw [pow_succ]
      calc q ^ n * q ≤ q ^ n * 1 := mul_le_mul_of_nonneg_left hq1 (by positivity)
        _ = q ^ n := mul_one _
    exact hstep.trans (hle_nat _)
  have hsum := add_le_add hpos hneg
  have hsplit : (∑ z ∈ S, q ^ z.natAbs) =
      (∑ z ∈ S.filter (fun z => 0 ≤ z), q ^ z.natAbs) +
        ∑ z ∈ S.filter (fun z => ¬ 0 ≤ z), q ^ z.natAbs := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  calc _ ≤ (1 - q)⁻¹ + (1 - q)⁻¹ := hsum
    _ = 2 * (1 - q)⁻¹ := by ring


lemma qpos_lt_one : (ENNReal.ofReal (Real.exp (-1)) : ℝ≥0∞) < 1 := by
  rw [ENNReal.ofReal_lt_one]
  exact Real.exp_lt_one_iff.mpr (by norm_num)

lemma ofReal_exp_term (C : ℝ) (hC : 0 ≤ C) (y s : ℤ) :
    ENNReal.ofReal (C * Real.exp (-|(y : ℝ) - (s : ℝ)|)) =
      ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (-1)) : ℝ≥0∞) ^ ((y - s).natAbs) := by
  have haux : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
    intro z
    cases z with
    | ofNat n => simp
    | negSucc n => simp [Int.negSucc_eq]
  have hnat : ((y - s).natAbs : ℝ) = |(y : ℝ) - (s : ℝ)| := by
    have h1 := haux (y - s)
    push_cast at h1
    exact h1
  have hexp : Real.exp (-|(y : ℝ) - (s : ℝ)|) = (Real.exp (-1)) ^ ((y - s).natAbs) := by
    rw [← hnat]
    induction (y - s).natAbs with
    | zero => simp
    | succ k ih => rw [pow_succ, ← ih]; rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [hexp, ENNReal.ofReal_mul hC]
  congr 1
  clear hexp
  induction (y - s).natAbs with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact ENNReal.ofReal_mul (pow_nonneg (Real.exp_pos (-1)).le k)

lemma tsum_ofReal_exp_le (C : ℝ) (hC : 0 ≤ C) (s : ℤ) :
    (∑' y : ℤ, ENNReal.ofReal (C * Real.exp (-|(y : ℝ) - (s : ℝ)|))) ≤
      ENNReal.ofReal C * (2 * (1 - (ENNReal.ofReal (Real.exp (-1)) : ℝ≥0∞))⁻¹) := by
  have hq := qpos_lt_one
  have hstep1 : ∀ y : ℤ, ENNReal.ofReal (C * Real.exp (-|(y : ℝ) - (s : ℝ)|)) =
      ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (-1)) : ℝ≥0∞) ^ ((y - s).natAbs) :=
    fun y => ofReal_exp_term C hC y s
  simp_rw [hstep1]
  rw [ENNReal.tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have heq : (∑' y : ℤ, (ENNReal.ofReal (Real.exp (-1)) : ℝ≥0∞) ^ ((y - s).natAbs)) =
      ∑' z : ℤ, (ENNReal.ofReal (Real.exp (-1)) : ℝ≥0∞) ^ z.natAbs := by
    have e := (Equiv.addRight (-s)).tsum_eq (fun z : ℤ => (ENNReal.ofReal (Real.exp (-1)) : ℝ≥0∞) ^ z.natAbs)
    simpa [sub_eq_add_neg] using e
  rw [heq]
  exact qpow_znat_le qpos_lt_one

def boxTerm {Ω : Type*} (N : Ω → Counts) (B : Ω → Bits) (hor : Time) (y s : ℤ) (ω : Ω) : ℝ≥0∞ :=
  ({ω | (|(y : ℝ) - (s : ℝ)| - 2) / 4 ≤
      (scoreDepth (N ω) s (initialWindow hor) .output : ℝ)}.indicator
    (fun ω => ENNReal.ofReal (l0Val (N ω) (B ω) hor y))) ω

lemma boxTerm_nonneg {Ω : Type*} (N : Ω → Counts) (B : Ω → Bits) (hor : Time) (y s : ℤ) (ω : Ω) :
    (0 : ℝ≥0∞) ≤ boxTerm N B hor y s ω := by
  unfold boxTerm Set.indicator
  split_ifs <;> exact bot_le

lemma boxTerm_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} (hMC : MarkedClocks α P N B)
    (hor : Time) (y s : ℤ) : AEMeasurable (boxTerm N B hor y s) P := by
  unfold boxTerm
  have hDs_ae : AEMeasurable (fun ω => (scoreDepth (N ω) s (initialWindow hor) .output : ℝ)) P := by
    have h1 := (full_depth hMC.1 s (initialWindow hor) .output).2.1
    exact (by fun_prop : Measurable (fun n : ℕ => (n : ℝ))).comp_aemeasurable h1
  have hA_nm : NullMeasurableSet {ω | (|(y : ℝ) - (s : ℝ)| - 2) / 4 ≤
      (scoreDepth (N ω) s (initialWindow hor) .output : ℝ)} P :=
    nullMeasurableSet_le measurable_const.aemeasurable hDs_ae
  have hx_ae : AEMeasurable (fun ω => l0Val (N ω) (B ω) hor y) P := by
    have h := lineScore_ae (cell_inputs hMC) y (initialWindow hor) .output 0
    simpa only [l0Val, Function.comp_apply] using h
  have hx_of : AEMeasurable (fun ω => ENNReal.ofReal (l0Val (N ω) (B ω) hor y)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable hx_ae
  exact (aemeasurable_indicator_iff₀ hA_nm).mpr hx_of.restrict

lemma boxTerm_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} (hMC : MarkedClocks α P N B)
    (hg : ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω)) (hor : Time) (y s : ℤ) :
    (∫⁻ ω, boxTerm N B hor y s ω ∂P) ≤
      ENNReal.ofReal ((envK hor * Real.exp 2) * Real.exp (-|(y : ℝ) - (s : ℝ)|)) := by
  unfold boxTerm
  exact inner_young_delta hMC hg hor 2 y s

lemma fin_sum_le_tsum_enn {ι : Type*} [Countable ι] (f : ι → ℝ≥0∞) (F : Finset ι) :
    ∑ x ∈ F, f x ≤ ∑' x : ι, f x := by
  rw [tsum_eq_iSup_sum]
  exact le_iSup (fun S : Finset ι => ∑ x ∈ S, f x) F

lemma box_sum_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω))
    (hor : Time) (Srefs : Finset ℤ) (Fbox : Counts → Finset ℤ)
    (hFmem : ∀ n, good n → ∀ y ∈ Fbox n, ∃ s ∈ Srefs,
      |(y : ℝ) - (s : ℝ)| ≤ 4 * (scoreDepth n s (initialWindow hor) .output : ℝ) + 2) :
    (∫⁻ ω, ENNReal.ofReal (∑ y ∈ Fbox (N ω), l0Val (N ω) (B ω) hor y) ∂P) ≤
      (Srefs.card : ℝ≥0∞) *
        (ENNReal.ofReal (envK hor * Real.exp 2) *
          (2 * (1 - (ENNReal.ofReal (Real.exp (-1)) : ℝ≥0∞))⁻¹)) := by
  classical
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
  have hlin1 := lintegral_mono_ae hpoint
  have hbox_ae : ∀ s : ℤ, AEMeasurable (fun ω => ∑' y : ℤ, boxTerm N B hor y s ω) P :=
    fun s => AEMeasurable.tsum (fun y => boxTerm_ae hMC hor y s)
  rw [lintegral_finsetSum' Srefs (fun s _ => hbox_ae s)] at hlin1
  refine hlin1.trans ?_
  have hsumeq : ∑ s ∈ Srefs, (∫⁻ ω, ∑' y : ℤ, boxTerm N B hor y s ω ∂P) ≤
      ∑ _s ∈ Srefs, (ENNReal.ofReal (envK hor * Real.exp 2) *
        (2 * (1 - (ENNReal.ofReal (Real.exp (-1)) : ℝ≥0∞))⁻¹)) := by
    apply Finset.sum_le_sum
    intro s _
    have h1 : (∫⁻ ω, ∑' y : ℤ, boxTerm N B hor y s ω ∂P) =
        ∑' y : ℤ, (∫⁻ ω, boxTerm N B hor y s ω ∂P) := lintegral_tsum (fun y => boxTerm_ae hMC hor y s)
    rw [h1]
    have hterm : ∀ y : ℤ, (∫⁻ ω, boxTerm N B hor y s ω ∂P) ≤
        ENNReal.ofReal ((envK hor * Real.exp 2) * Real.exp (-|(y : ℝ) - (s : ℝ)|)) :=
      fun y => boxTerm_lintegral_le hMC hg hor y s
    have h2 := tsum_le_tsum hterm
    exact h2.trans (tsum_ofReal_exp_le (envK hor * Real.exp 2) (by have h1 : (0:ℝ) ≤ envK hor := (Real.exp_pos _).le; exact mul_nonneg h1 (Real.exp_pos 2).le) s)
  refine hsumeq.trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

lemma ind_lintegral_of_young {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Set Ω} (_hA : NullMeasurableSet A P)
    {u v : Ω → ℝ} (hu : AEMeasurable u P) (hv : AEMeasurable v P)
    (hu0 : ∀ᵐ ω ∂P, ω ∈ A → 0 ≤ u ω) (hv1 : ∀ᵐ ω ∂P, ω ∈ A → (1:ℝ) ≤ v ω)
    {B1 B2 : ℝ} (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hlu : (∫⁻ ω, ENNReal.ofReal (u ω ^ 2) ∂P) ≤ ENNReal.ofReal B1)
    (hlv : (∫⁻ ω, ENNReal.ofReal (v ω) ∂P) ≤ ENNReal.ofReal B2)
    (α : ℝ) (hα : 0 < α) :
    (∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal (u ω)) ω ∂P) ≤
      ENNReal.ofReal (α/2 * B1 + (1/(2*α)) * B2) := by
  have hα0 : (0 : ℝ) ≤ α := hα.le
  have hu2 : AEMeasurable (fun ω => u ω ^ 2) P :=
    (by fun_prop : Measurable (fun r : ℝ => r ^ 2)).comp_aemeasurable hu
  have hau2 : AEMeasurable (fun ω => ENNReal.ofReal ((α/2) * u ω ^ 2)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((by fun_prop : Measurable (fun r : ℝ => (α/2) * r ^ 2)).comp_aemeasurable hu)
  have hav : AEMeasurable (fun ω => ENNReal.ofReal ((1/(2*α)) * v ω)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((by fun_prop : Measurable (fun r : ℝ => (1/(2*α)) * r)).comp_aemeasurable hv)
  have hT_le : ∀ᵐ ω ∂P, A.indicator (fun ω => ENNReal.ofReal (u ω)) ω ≤
      ENNReal.ofReal ((α/2) * u ω ^ 2 + (1/(2*α)) * v ω) := by
    filter_upwards [hu0, hv1] with ω h1 h2
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem hωA]
      apply ENNReal.ofReal_le_ofReal
      have hyoung := young_real (x := u ω) (α := α) hα
      have hcoef : (0:ℝ) ≤ 1/(2*α) := by positivity
      have hv' := h2 hωA
      have hx' := h1 hωA
      nlinarith
    · rw [Set.indicator_of_notMem hωA]
      exact bot_le
  have hcalc : (∫⁻ ω, ENNReal.ofReal ((α/2) * u ω ^ 2 + (1/(2*α)) * v ω) ∂P) ≤
      ENNReal.ofReal (α/2 * B1 + (1/(2*α)) * B2) := by
    have hsplit : (∫⁻ ω, ENNReal.ofReal ((α/2) * u ω ^ 2 + (1/(2*α)) * v ω) ∂P) ≤
        (∫⁻ ω, ENNReal.ofReal ((α/2) * u ω ^ 2) ∂P) +
          ∫⁻ ω, ENNReal.ofReal ((1/(2*α)) * v ω) ∂P := by
      have hle := lintegral_mono (μ := P) (fun ω => ENNReal.ofReal_add_le
        (p := (α/2) * u ω ^ 2) (q := (1/(2*α)) * v ω))
      refine hle.trans_eq ?_
      exact lintegral_add_left' (f := fun ω => ENNReal.ofReal ((α/2) * u ω ^ 2)) hau2 _
    refine hsplit.trans ?_
    have h1 : (∫⁻ ω, ENNReal.ofReal ((α/2) * u ω ^ 2) ∂P) ≤
        ENNReal.ofReal ((α/2) * B1) := by
      have hof : ∀ ω, ENNReal.ofReal ((α/2) * u ω ^ 2) =
          ENNReal.ofReal (α/2) * ENNReal.ofReal (u ω ^ 2) :=
        fun ω => ENNReal.ofReal_mul (by positivity)
      simp_rw [hof]
      rw [lintegral_const_mul'' _ (f := fun ω => ENNReal.ofReal (u ω ^ 2))
        (ENNReal.measurable_ofReal.comp_aemeasurable hu2)]
      calc ENNReal.ofReal (α / 2) * (∫⁻ ω, ENNReal.ofReal (u ω ^ 2) ∂P)
          ≤ ENNReal.ofReal (α / 2) * ENNReal.ofReal B1 :=
            mul_le_mul_of_nonneg_left hlu (by positivity)
        _ = ENNReal.ofReal ((α / 2) * B1) := (ENNReal.ofReal_mul (by positivity)).symm
    have h2 : (∫⁻ ω, ENNReal.ofReal ((1/(2*α)) * v ω) ∂P) ≤
        ENNReal.ofReal ((1/(2*α)) * B2) := by
      have hof : ∀ ω, ENNReal.ofReal ((1/(2*α)) * v ω) =
          ENNReal.ofReal (1 / (2 * α)) * ENNReal.ofReal (v ω) :=
        fun ω => ENNReal.ofReal_mul (by positivity)
      simp_rw [hof]
      rw [lintegral_const_mul'' _ (f := fun ω => ENNReal.ofReal (v ω))
        (ENNReal.measurable_ofReal.comp_aemeasurable hv)]
      calc ENNReal.ofReal (1 / (2 * α)) * (∫⁻ ω, ENNReal.ofReal (v ω) ∂P)
          ≤ ENNReal.ofReal (1 / (2 * α)) * ENNReal.ofReal B2 :=
            mul_le_mul_of_nonneg_left hlv (by positivity)
        _ = ENNReal.ofReal ((1 / (2 * α)) * B2) := (ENNReal.ofReal_mul (by positivity)).symm
    refine (add_le_add h1 h2).trans_eq ?_
    exact (ENNReal.ofReal_add
      (mul_nonneg (by positivity : (0:ℝ) ≤ α/2) hB1)
      (mul_nonneg (by positivity : (0:ℝ) ≤ 1/(2*α)) hB2)).symm
  have hmono := lintegral_mono_ae hT_le
  exact hmono.trans hcalc

end TetrominoDeposition.Exchange.PriceIdentity

module
public import TetrominoDeposition.Exchange.PriceIdentity.JumpBox
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical
namespace TetrominoDeposition.Exchange.PriceIdentity
open Graphical Cell PriceTable

lemma hc22 : (2 : ℝ).HolderConjugate 2 := by
  constructor <;> norm_num

lemma tsum_hoelder2 {f g : ℤ → ℝ≥0∞} :
    (∑' i : ℤ, f i * g i) ≤ (∑' i : ℤ, f i ^ 2) ^ (1/2 : ℝ) * (∑' i : ℤ, g i ^ 2) ^ (1/2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℤ) hc22
    (measurable_of_countable (f := f)).aemeasurable (measurable_of_countable (f := g)).aemeasurable
  rw [lintegral_count] at h
  have h2a : (fun i : ℤ => f i ^ (2:ℝ)) = fun i : ℤ => f i ^ (2:ℕ) := by
    funext i
    exact ENNReal.rpow_natCast (f i) 2
  have h2b : (fun i : ℤ => g i ^ (2:ℝ)) = fun i : ℤ => g i ^ (2:ℕ) := by
    funext i
    exact ENNReal.rpow_natCast (g i) 2
  rw [h2a, h2b] at h
  simp only [lintegral_count, Pi.mul_apply] at h
  exact h

def envKθ (hor : Time) (θ : ℝ) : ℝ := Real.exp (Real.exp θ * (24 * (hor : ℝ)))

lemma epsθ_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} {B : Ω → Bits} {α : unitInterval}
    (hMC : MarkedClocks α P N B) (hor : Time) (z : ℤ) (θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * (scoreDepth (N ω) z (initialWindow hor) .output : ℝ))) P ∧
      (∫ ω, Real.exp (θ * (scoreDepth (N ω) z (initialWindow hor) .output : ℝ)) ∂P) ≤ envKθ hor θ ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (scoreDepth (N ω) z (initialWindow hor) .output : ℝ))) ∂P) ≤
        ENNReal.ofReal (envKθ hor θ) := by
  have hC : Clocks P N := hMC.1
  have hf := (full_depth hC z (initialWindow hor) .output).2.2.2.2 θ
  have hv1 : ((initialWindow hor).val.1 : ℝ) = 0 := rfl
  have hv2 : ((initialWindow hor).val.2 : ℝ) = (hor : ℝ) := rfl
  have hmean : (∫ ω, Real.exp (θ * (scoreDepth (N ω) z (initialWindow hor) .output : ℝ)) ∂P) ≤ envKθ hor θ := by
    unfold envKθ
    have ha0 : (24 * (((initialWindow hor).val.2 : ℝ) - (initialWindow hor).val.1)) =
        24 * (hor : ℝ) := by rw [hv1, hv2, sub_zero]
    rw [ha0] at hf
    exact hf.2
  have hnn : ∀ᵐ ω ∂P, (0 : ℝ) ≤ Real.exp (θ * (scoreDepth (N ω) z (initialWindow hor) .output : ℝ)) :=
    Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le
  have heq := ofReal_integral_eq_lintegral_ofReal (f := fun ω => Real.exp (θ * (scoreDepth (N ω) z (initialWindow hor) .output : ℝ))) hf.1 hnn
  refine ⟨hf.1, hmean, ?_⟩
  rw [← heq]
  exact ENNReal.ofReal_le_ofReal hmean

lemma expShift_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} {B : Ω → Bits} {α : unitInterval}
    (hMC : MarkedClocks α P N B) (hor : Time) (s0 : ℤ) (θ δ : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (scoreDepth (N ω) s0 (initialWindow hor) .output : ℝ) - θ * δ)) ∂P) ≤
      ENNReal.ofReal (Real.exp (-θ * δ) * envKθ hor θ) := by
  have hDs := epsθ_bound hMC hor s0 θ
  set b2 : Ω → ℝ := fun ω => Real.exp (θ * (scoreDepth (N ω) s0 (initialWindow hor) .output : ℝ) - θ * δ) with hb2def
  have hb2_eq : b2 = fun ω => Real.exp (-θ * δ) *
      Real.exp (θ * (scoreDepth (N ω) s0 (initialWindow hor) .output : ℝ)) := by
    funext ω
    simp only [b2]
    rw [← Real.exp_add]
    congr 1
    ring
  have hb2_int : Integrable b2 P := by
    rw [hb2_eq]
    exact hDs.1.const_mul _
  have hb2_lint : (∫⁻ ω, ENNReal.ofReal (b2 ω) ∂P) ≤
      ENNReal.ofReal (Real.exp (-θ * δ) * envKθ hor θ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hb2_int
      (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    rw [hb2_eq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hDs.2.1 (Real.exp_pos _).le
  unfold b2 at hb2_lint
  exact hb2_lint

lemma l0Val_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} {B : Ω → Bits} {α : unitInterval}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω))
    (hor : Time) (y : ℤ) :
    (∫⁻ ω, ENNReal.ofReal (l0Val (N ω) (B ω) hor y) ∂P) ≤ ENNReal.ofReal (envK hor) := by
  have hDy := eps8_bound hMC hor y
  have hbd : ∀ᵐ ω ∂P, l0Val (N ω) (B ω) hor y ≤
      Real.exp (8 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ)) := by
    filter_upwards [hg] with ω hω
    have hx0 : 0 ≤ l0Val (N ω) (B ω) hor y := l0Val_nonneg (b := B ω) hω.1 hω.2 hor y
    have hxu := score_bound (b := marks (B ω)) (z := y) (w := initialWindow hor)
      (side := .output) (u := 0) hω.1 hω.2
    simp only [abs_zero, add_zero, mul_one] at hxu
    have he := Real.add_one_le_exp (8 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ))
    unfold l0Val at hx0 ⊢
    nlinarith
  have h1 : (∫⁻ ω, ENNReal.ofReal (l0Val (N ω) (B ω) hor y) ∂P) ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (8 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ))) ∂P := by
    apply lintegral_mono_ae
    filter_upwards [hbd] with ω hω
    exact ENNReal.ofReal_le_ofReal hω
  exact h1.trans hDy.2.2

lemma l0Val_sq_le_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Counts} {B : Ω → Bits}
    (hg : ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω)) (hor : Time) (y : ℤ) :
    ∀ᵐ ω ∂P, l0Val (N ω) (B ω) hor y ^ 2 ≤
      Real.exp (8 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ)) := by
  filter_upwards [hg] with ω hω
  have hx0 : 0 ≤ l0Val (N ω) (B ω) hor y := l0Val_nonneg (b := B ω) hω.1 hω.2 hor y
  have hxu := score_bound (b := marks (B ω)) (z := y) (w := initialWindow hor)
    (side := .output) (u := 0) hω.1 hω.2
  simp only [abs_zero, add_zero, mul_one] at hxu
  have hD0 : (0 : ℝ) ≤ (scoreDepth (N ω) y (initialWindow hor) .output : ℝ) := by positivity
  have hsq := sq_le_exp_two_mul (show (0:ℝ) ≤ 4 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ) by positivity)
  rw [show 2 * (4 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ)) =
    8 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ) by ring] at hsq
  unfold l0Val at hx0 ⊢
  nlinarith

lemma l0Val_sq_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω))
    (hor : Time) (y : ℤ) :
    (∫⁻ ω, ENNReal.ofReal (l0Val (N ω) (B ω) hor y ^ 2) ∂P) ≤ ENNReal.ofReal (envK hor) := by
  have hDy := eps8_bound hMC hor y
  have h1 : (∫⁻ ω, ENNReal.ofReal (l0Val (N ω) (B ω) hor y ^ 2) ∂P) ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (8 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ))) ∂P := by
    apply lintegral_mono_ae
    filter_upwards [l0Val_sq_le_exp hg hor y] with ω hω
    exact ENNReal.ofReal_le_ofReal hω
  exact h1.trans hDy.2.2

lemma l0Val4_exp_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Counts} {B : Ω → Bits}
    (hg : ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω)) (hor : Time) (y : ℤ) :
    ∀ᵐ ω ∂P, (l0Val (N ω) (B ω) hor y ^ 2) ^ 2 ≤
      Real.exp (16 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ)) := by
  filter_upwards [l0Val_sq_le_exp hg hor y, hg] with ω h1 hω
  have h0 : (0:ℝ) ≤ l0Val (N ω) (B ω) hor y ^ 2 := sq_nonneg _
  have he0 : (0:ℝ) ≤ Real.exp (8 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ)) := (Real.exp_pos _).le
  have hpow := pow_le_pow_left₀ h0 h1 2
  have hex : (Real.exp (8 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ))) ^ 2 =
      Real.exp (16 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hex] at hpow
  exact hpow

lemma l0Val4_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω))
    (hor : Time) (y : ℤ) :
    (∫⁻ ω, ENNReal.ofReal ((l0Val (N ω) (B ω) hor y ^ 2) ^ 2) ∂P) ≤
      ENNReal.ofReal (envKθ hor 16) := by
  have hDy := epsθ_bound hMC hor y 16
  have h1 : (∫⁻ ω, ENNReal.ofReal ((l0Val (N ω) (B ω) hor y ^ 2) ^ 2) ∂P) ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (16 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ))) ∂P := by
    apply lintegral_mono_ae
    filter_upwards [l0Val4_exp_ae hg hor y] with ω hω
    exact ENNReal.ofReal_le_ofReal hω
  exact h1.trans hDy.2.2

lemma eps_bound_lower (y s : ℤ) : -(1/2 : ℝ) ≤ (|(y : ℝ) - (s : ℝ)| - 2) / 4 := by
  have h := abs_nonneg ((y : ℝ) - (s : ℝ))
  linarith

lemma hinv_exp16 (eps : ℝ) : (2 * Real.exp (-16 * eps))⁻¹ = Real.exp (16 * eps) / 2 := by
  have hne : (2 * Real.exp (-16 * eps)) ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne]
  calc (1 : ℝ) = Real.exp (-16 * eps) * Real.exp (16 * eps) := by
        rw [← Real.exp_add]
        simp
    _ = (2 * Real.exp (-16 * eps)) * (Real.exp (16 * eps) / 2) := by ring

lemma hL2_test (K24 eps : ℝ) :
    Real.exp (4 * eps) * ((1 / (2 * Real.exp (-16 * eps))) * (Real.exp (-24 * eps) * K24)) =
      (K24 / 2) * Real.exp (-4 * eps) := by
  have hinv : (1 / (2 * Real.exp (-16 * eps))) = Real.exp (16 * eps) / 2 := by
    rw [one_div]
    exact hinv_exp16 eps
  have hexp : Real.exp (4 * eps) * (Real.exp (16 * eps) * Real.exp (-24 * eps)) = Real.exp (-4 * eps) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc Real.exp (4 * eps) * ((1 / (2 * Real.exp (-16 * eps))) * (Real.exp (-24 * eps) * K24))
      = K24 / 2 * (Real.exp (4 * eps) * (Real.exp (16 * eps) * Real.exp (-24 * eps))) := by rw [hinv]; ring
    _ = (K24 / 2) * Real.exp (-4 * eps) := by rw [hexp]

lemma real_piece_le (K16 K24 eps : ℝ) (hK16 : 0 ≤ K16) (_hK24 : 0 ≤ K24) (h : -(1/2 : ℝ) ≤ eps) :
    Real.exp (4 * eps) * (Real.exp (-16 * eps) / 2 * K16 +
        (1 / (2 * Real.exp (-16 * eps))) * (Real.exp (-24 * eps) * K24)) ≤
      ((K16 / 2) * Real.exp 4 + K24 / 2) * Real.exp (-4 * eps) := by
  have hL1 : Real.exp (4 * eps) * (Real.exp (-16 * eps) / 2 * K16) =
      (K16 / 2) * Real.exp (-12 * eps) := by
    have hp : Real.exp (4 * eps) * Real.exp (-16 * eps) = Real.exp (-12 * eps) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (4 * eps) * (Real.exp (-16 * eps) / 2 * K16)
        = K16 / 2 * (Real.exp (4 * eps) * Real.exp (-16 * eps)) := by ring
      _ = (K16 / 2) * Real.exp (-12 * eps) := by rw [hp]
  have hL2 := hL2_test K24 eps
  have h12 : Real.exp (-12 * eps) ≤ Real.exp 4 * Real.exp (-4 * eps) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have h1 : (K16 / 2) * Real.exp (-12 * eps) ≤ (K16 / 2) * (Real.exp 4 * Real.exp (-4 * eps)) :=
    mul_le_mul_of_nonneg_left h12 (by positivity)
  calc Real.exp (4 * eps) * (Real.exp (-16 * eps) / 2 * K16 +
      (1 / (2 * Real.exp (-16 * eps))) * (Real.exp (-24 * eps) * K24))
      = (K16 / 2) * Real.exp (-12 * eps) + (K24 / 2) * Real.exp (-4 * eps) := by
        rw [mul_add, hL1, hL2]
    _ ≤ (K16 / 2) * (Real.exp 4 * Real.exp (-4 * eps)) + (K24 / 2) * Real.exp (-4 * eps) :=
        add_le_add h1 le_rfl
    _ = ((K16 / 2) * Real.exp 4 + K24 / 2) * Real.exp (-4 * eps) := by ring

lemma ofReal_exp_rate_term (c C : ℝ) (hC : 0 ≤ C) (y s : ℤ) :
    ENNReal.ofReal (C * Real.exp (-c * |(y : ℝ) - (s : ℝ)|)) =
      ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (-c)) : ℝ≥0∞) ^ ((y - s).natAbs) := by
  have haux : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
    intro z
    cases z with
    | ofNat n => simp
    | negSucc n => simp [Int.negSucc_eq]
  have hnat : ((y - s).natAbs : ℝ) = |(y : ℝ) - (s : ℝ)| := by
    have h1 := haux (y - s)
    push_cast at h1
    exact h1
  have hexp : Real.exp (-c * |(y : ℝ) - (s : ℝ)|) = (Real.exp (-c)) ^ ((y - s).natAbs) := by
    have hbase : Real.exp (-c * |(y : ℝ) - (s : ℝ)|) = Real.exp (-c * (((y - s).natAbs : ℕ) : ℝ)) := by
      rw [hnat]
    rw [hbase]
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
    exact ENNReal.ofReal_mul (pow_nonneg (Real.exp_pos (-c)).le k)

lemma tsum_ofReal_exp_rate_le (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (s : ℤ) :
    (∑' y : ℤ, ENNReal.ofReal (C * Real.exp (-c * |(y : ℝ) - (s : ℝ)|))) ≤
      ENNReal.ofReal C * (2 * (1 - (ENNReal.ofReal (Real.exp (-c)) : ℝ≥0∞))⁻¹) := by
  have hclt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq : (ENNReal.ofReal (Real.exp (-c)) : ℝ≥0∞) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact hclt
  have hstep1 : ∀ y : ℤ, ENNReal.ofReal (C * Real.exp (-c * |(y : ℝ) - (s : ℝ)|)) =
      ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (-c)) : ℝ≥0∞) ^ ((y - s).natAbs) :=
    fun y => ofReal_exp_rate_term c C hC y s
  simp_rw [hstep1]
  rw [ENNReal.tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have heq : (∑' y : ℤ, (ENNReal.ofReal (Real.exp (-c)) : ℝ≥0∞) ^ ((y - s).natAbs)) =
      ∑' z : ℤ, (ENNReal.ofReal (Real.exp (-c)) : ℝ≥0∞) ^ z.natAbs := by
    have e := (Equiv.addRight (-s)).tsum_eq (fun z : ℤ => (ENNReal.ofReal (Real.exp (-c)) : ℝ≥0∞) ^ z.natAbs)
    simpa [sub_eq_add_neg] using e
  rw [heq]
  exact qpow_znat_le hq

end TetrominoDeposition.Exchange.PriceIdentity

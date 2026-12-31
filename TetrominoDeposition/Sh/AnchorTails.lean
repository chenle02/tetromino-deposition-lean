/- Le Chen. T:sh-order. -/
module

public import TetrominoDeposition.Sh.AnchorMeansProof
public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Anchor

open Graphical Cell

variable {ρ u v g : ℝ} {side : EndFixed}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

/-! ### Superadditive functions of real time -/

lemma multiple_le {m : Time → ℝ} (h0 : ∀ t, 0 ≤ m t) (ha : ∀ a b, m a + m b ≤ m (a+b))
    (a r : Time) (k : ℕ) : k * m a ≤ m (k*a+r) := by
  induction k with
  | zero => simpa using h0 r
  | succ k ih =>
    have := ha a (k*a+r)
    rw [show a + (k*a+r) = ((k+1 : ℕ) : Time)*a+r by push_cast; ring] at this
    push_cast at this ⊢
    linarith

/-- The number of full blocks of length a in t. -/
lemma blocks {a t : Time} (ha : 0 < a) : ∃ (k : ℕ) (r : Time), t = k*a+r ∧
    (t : ℝ) - a ≤ k*a ∧ (k*a : ℝ) ≤ t := by
  let k := ⌊(t:ℝ)/a⌋₊
  have ha' : (0:ℝ) < a := ha
  have h₁ : (k:ℝ)*a ≤ t := (le_div_iff₀ ha').mp (Nat.floor_le (by positivity))
  have h₂ : (t:ℝ) < (k+1)*a := (div_lt_iff₀ ha').mp (Nat.lt_floor_add_one _)
  have h₃ : (k:Time)*a ≤ t := by exact_mod_cast h₁
  exact ⟨k,t-k*a,(add_tsub_cancel_of_le h₃).symm,by linarith,h₁⟩

/-- A nonnegative superadditive function with a linear bound has a rate. -/
lemma rate_limit {m : Time → ℝ} (h0 : ∀ t, 0 ≤ m t) (ha : ∀ a b, m a + m b ≤ m (a+b)) {C : ℝ}
    (hC : ∀ t : Time, m t ≤ C*t) :
    IsLUB ((fun t : Time => m t/t) '' Ioi 0) (sSup ((fun t : Time => m t/t) '' Ioi 0)) ∧
      Tendsto (fun t : Time => m t/t) atTop (𝓝 (sSup ((fun t : Time => m t/t) '' Ioi 0))) := by
  have hl : IsLUB ((fun t : Time => m t/t) '' Ioi 0)
      (sSup ((fun t : Time => m t/t) '' Ioi 0)) := by
    refine isLUB_csSup ⟨_,mem_image_of_mem _ (mem_Ioi.mpr one_pos)⟩ ⟨C,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (div_le_iff₀ (show (0:ℝ) < t from ht)).mpr (hC t)
  refine ⟨hl,tendsto_order.mpr ⟨fun L hL => ?_,fun L hL => ?_⟩⟩
  · obtain ⟨_,⟨a,ha0,rfl⟩,hr⟩ := exists_lt_of_lt_csSup
      ⟨_,mem_image_of_mem _ (mem_Ioi.mpr (one_pos : (0:Time) < 1))⟩ hL
    have ha' : (0:ℝ) < a := ha0
    have hlim : Tendsto (fun t : Time => (t:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr
      tendsto_id
    filter_upwards [hlim.eventually_gt_atTop (m a/(m a/a-L)),eventually_gt_atTop 0]
      with t ht ht0
    have ht' : (0:ℝ) < t := ht0
    obtain ⟨k,r,e,hk,-⟩ := blocks (t:=t) ha0
    have hm := multiple_le h0 ha a r k
    rw [← e] at hm
    have hq : m a = m a/a*a := (div_mul_cancel₀ _ ha'.ne').symm
    have h₁ := (div_lt_iff₀ (sub_pos.mpr hr)).mp ht
    have h₂ : m a/a*((t:ℝ)-a) ≤ m a/a*(k*a) :=
      mul_le_mul_of_nonneg_left hk (div_nonneg (h0 a) ha'.le)
    rw [lt_div_iff₀ ht']
    have h₃ : m a/a*(k*a) = k*m a := by field_simp
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (hl.1 (mem_image_of_mem _ ht)).trans_lt hL

/-! ### Exponential moments of one score -/

/-- The score of a fixed duration, from the site zero. -/
def scoreIn (ρ : ℝ) (N : Ω → Counts) (side : EndFixed) (u : ℝ) (t : Time) (ω : Ω) : ℝ :=
  score ρ (N ω) full 0 (initialWindow t) side u

lemma low_int (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (u : ℝ) (t : Time)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun ω => Real.exp (-θ * scoreIn ρ N side u t ω)) P := by
  refine Integrable.of_bound
    (((score_int hρ h 0 _ side u).1.aemeasurable.const_mul _).exp.aestronglyMeasurable) 1 ?_
  filter_upwards [score_nonneg hρ h 0 (initialWindow t) side u] with ω e
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) e

lemma low_ofReal (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (u : ℝ) (t : Time)
    {θ : ℝ} (hθ : 0 ≤ θ) : ENNReal.ofReal (mgf (scoreIn ρ N side u t) P (-θ)) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * scoreIn ρ N side u t ω)) ∂P :=
  ofReal_integral_eq_lintegral_ofReal (low_int hρ h side u t hθ)
    (ae_of_all _ fun _ => Real.exp_nonneg _)

/-- The lower exponential moment is submultiplicative in time. -/
lemma low_mul (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (u : ℝ) (a b : Time)
    {θ : ℝ} (hθ : 0 ≤ θ) : mgf (scoreIn ρ N side u (a+b)) P (-θ) ≤
      mgf (scoreIn ρ N side u a) P (-θ) * mgf (scoreIn ρ N side u b) P (-θ) := by
  obtain ⟨X,Y,A,F,G,hX,hY,hi,hA,hF,hG,hc,hle,lF,lG⟩ := two_legs hρ h side 0 u a b
  let φ : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-θ*x))
  have hφ : Measurable φ := (measurable_id.const_mul (-θ)).exp.ennreal_ofReal
  have key := choice_mul hX hY hi hA hc (K := fun c => φ (F c)) (hφ.comp hF)
    (V := fun i c => φ (G i c)) (fun i => hφ.comp (hG i))
    (fun i => (((lG i).comp hφ).lintegral_eq.trans (low_ofReal hρ h side u b hθ).symm).le)
    (W := fun ω => φ (scoreIn ρ N side u (a+b) ω)) (by
      filter_upwards [hle] with ω h₁ i hω
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have := mul_le_mul_of_nonneg_left (h₁ i hω) hθ
      unfold scoreIn
      linarith)
  have eF : ∫⁻ ω, φ (F (X ω)) ∂P = ENNReal.ofReal (mgf (scoreIn ρ N side u a) P (-θ)) :=
    (lF.comp hφ).lintegral_eq.trans (low_ofReal hρ h side u a hθ).symm
  rw [eF,← low_ofReal hρ h side u (a+b) hθ,
    ← ENNReal.ofReal_mul mgf_nonneg] at key
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg mgf_nonneg mgf_nonneg)).mp key

lemma low_one (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (u : ℝ) (t : Time)
    {θ : ℝ} (hθ : 0 ≤ θ) : mgf (scoreIn ρ N side u t) P (-θ) ≤ 1 := by
  have := integral_mono_ae (low_int hρ h side u t hθ) (integrable_const (1:ℝ)) (by
    filter_upwards [score_nonneg hρ h 0 (initialWindow t) side u] with ω e
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) e))
  simpa [mgf] using this

lemma low_pow (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (u : ℝ) (a r : Time)
    {θ : ℝ} (hθ : 0 ≤ θ) (k : ℕ) : mgf (scoreIn ρ N side u (k*a+r)) P (-θ) ≤
      mgf (scoreIn ρ N side u a) P (-θ) ^ k := by
  induction k with
  | zero => simpa using low_one hρ h side u r hθ
  | succ k ih =>
    rw [show ((k+1 : ℕ) : Time)*a+r = a + (k*a+r) by push_cast; ring,pow_succ']
    exact (low_mul hρ h side u a _ hθ).trans (mul_le_mul_of_nonneg_left ih mgf_nonneg)

lemma exp_quadratic {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x^2 := by
  rcases le_total x 1 with h | h
  · have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := -x)
      (by rwa [abs_neg,abs_of_nonneg hx]))).2
    nlinarith
  · have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    nlinarith

lemma low_first (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (u : ℝ) (a : Time) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ : ℝ, 0 ≤ θ → mgf (scoreIn ρ N side u a) P (-θ) ≤
      Real.exp (-θ * fieldMean ρ P N side 0 a u + θ^2*B) := by
  have hi : Integrable (scoreIn ρ N side u a) P := score_int hρ h 0 (initialWindow a) side u
  obtain ⟨C,-,hC⟩ := anchorMoments.1 2 (span (initialWindow a))
  have h2 : Integrable (fun ω => scoreIn ρ N side u a ω ^ 2) P :=
    MemLp.integrable_sq (by
      have := ((hC ρ hρ _ P N h _ le_rfl).1 0 side u).1
      simp only [ENNReal.coe_ofNat] at this
      exact this)
  have i₁ (θ : ℝ) : Integrable (fun ω => 1 - θ * scoreIn ρ N side u a ω) P :=
    (integrable_const 1).sub (hi.const_mul θ)
  refine ⟨∫ ω, scoreIn ρ N side u a ω ^ 2 ∂P,integral_nonneg fun _ => sq_nonneg _,
    fun θ hθ => ?_⟩
  have hs : Integrable (fun ω => 1 - θ * scoreIn ρ N side u a ω +
      θ^2 * scoreIn ρ N side u a ω ^ 2) P :=
    (i₁ θ).add (h2.const_mul _)
  have hle := integral_mono_ae (low_int hρ h side u a hθ) hs (by
    filter_upwards [score_nonneg hρ h 0 (initialWindow a) side u] with ω e
    have := exp_quadratic (mul_nonneg hθ e)
    change Real.exp (-θ * scoreIn ρ N side u a ω) ≤ _
    rw [neg_mul,← mul_pow]
    exact this)
  have e : ∫ ω, (1 - θ * scoreIn ρ N side u a ω + θ^2 * scoreIn ρ N side u a ω ^ 2) ∂P =
      1 - θ * fieldMean ρ P N side 0 a u + θ^2 * ∫ ω, scoreIn ρ N side u a ω ^ 2 ∂P := by
    rw [integral_add (i₁ θ) (h2.const_mul _),
      integral_sub (integrable_const 1) (hi.const_mul θ),integral_const_mul,integral_const_mul]
    simp [fieldMean,scoreIn]
  refine (hle.trans_eq e).trans ?_
  have := Real.add_one_le_exp (-θ * fieldMean ρ P N side 0 a u +
    θ^2 * ∫ ω, scoreIn ρ N side u a ω ^ 2 ∂P)
  linarith

lemma time_atTop : Tendsto (fun t : Time => (t:ℝ)) atTop atTop :=
  NNReal.tendsto_coe_atTop.mpr tendsto_id

/-- The score per unit time is rarely below the speed. -/
lemma lower_tail (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (u : ℝ)
    (hg : IsLUB ((fun t : Time => fieldMean ρ P N side 0 t u/t) '' Ioi 0) g) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun t : Time => P.real {ω | scoreIn ρ N side u t ω ≤ (g-ε)*t}) atTop (𝓝 0) := by
  obtain ⟨_,⟨a,ha,rfl⟩,hr,-⟩ := hg.exists_between (show g - ε/4 < g by linarith)
  have ha' : (0:ℝ) < a := ha
  obtain ⟨B,hB,hq⟩ := low_first hρ h side u a
  let θ := ε*a/(4*(B+1))
  have hθ : 0 < θ := by positivity
  have hθB : θ*B ≤ ε/4*a := by
    have : θ*(B+1) = ε/4*a := by
      simp only [θ]
      field_simp
    nlinarith
  let r := g - ε/2
  have first : mgf (scoreIn ρ N side u a) P (-θ) ≤ Real.exp (-(θ*r*a)) := by
    refine (hq θ hθ.le).trans (Real.exp_le_exp.mpr ?_)
    have h₁ := (lt_div_iff₀ ha').mp hr
    have h₂ := mul_le_mul_of_nonneg_left h₁.le hθ.le
    have h₃ := mul_le_mul_of_nonneg_left hθB hθ.le
    simp only [r]
    nlinarith
  have bound (t : Time) : P.real {ω | scoreIn ρ N side u t ω ≤ (g-ε)*t} ≤
      Real.exp (θ*|r| *a + -(θ*ε/2)*t) := by
    obtain ⟨k,s,e,hk,hk'⟩ := blocks (t:=t) ha
    have h₁ := measure_le_le_exp_mul_mgf (μ := P) (X := scoreIn ρ N side u t) ((g-ε)*t)
      (neg_nonpos.mpr hθ.le) (low_int hρ h side u t hθ.le)
    refine h₁.trans ?_
    have h₂ : mgf (scoreIn ρ N side u t) P (-θ) ≤ Real.exp (-(θ*r*a)) ^ k := by
      have := low_pow hρ h side u a s hθ.le k
      rw [← e] at this
      exact this.trans (pow_le_pow_left₀ mgf_nonneg first k)
    refine (mul_le_mul_of_nonneg_left h₂ (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_natCast_mul,← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h₃ : r*t - r*(k*a) ≤ |r| *a := by
      rw [← mul_sub]
      calc
        _ ≤ |r| * ((t:ℝ)-k*a) := mul_le_mul_of_nonneg_right (le_abs_self r) (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg r)
    have h₄ := mul_le_mul_of_nonneg_left h₃ hθ.le
    simp only [r] at h₄ ⊢
    nlinarith
  refine squeeze_zero (fun _ => measureReal_nonneg) bound (Real.tendsto_exp_atBot.comp ?_)
  exact tendsto_atBot_add_const_left _ _
    (time_atTop.const_mul_atTop_of_neg (by linarith [mul_pos hθ hε]))

/-- The score per unit time is rarely above the speed. -/
lemma upper_tail (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (u : ℝ)
    (hg : IsLUB ((fun t : Time => fieldMean ρ P N side 0 t u/t) '' Ioi 0) g) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun t : Time => P.real {ω | (g+ε)*t ≤ scoreIn ρ N side u t ω}) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun t =>
    ha.trans_le measureReal_nonneg,fun δ hδ => ?_⟩
  let η := ε*δ/4
  have hη : 0 < η := by positivity
  have low := (lower_tail hρ h side u hg hη).const_mul |g-η|
  rw [mul_zero] at low
  filter_upwards [low.eventually_lt_const (show 0 < ε*δ/4 by positivity),eventually_gt_atTop 0]
    with t ht ht0
  have ht' : (0:ℝ) < t := ht0
  have hm := score_int hρ h 0 (initialWindow t) side u
  let U := {ω | (g+ε)*t ≤ scoreIn ρ N side u t ω}
  let A := {ω | scoreIn ρ N side u t ω ≤ (g-η)*t}
  have mU : NullMeasurableSet U P := hm.1.aemeasurable.nullMeasurable measurableSet_Ici
  have mA : NullMeasurableSet A P := hm.1.aemeasurable.nullMeasurable measurableSet_Iic
  have iU : ∫ ω, U.indicator (fun _ => ε*t) ω ∂P = P.real U * (ε*t) := by
    rw [integral_indicator₀ mU,setIntegral_const,smul_eq_mul]
  have iA : ∫ ω, A.indicator (fun _ => |g-η| *t) ω ∂P = P.real A * (|g-η| *t) := by
    rw [integral_indicator₀ mA,setIntegral_const,smul_eq_mul]
  have jU : Integrable (U.indicator fun _ => ε*(t:ℝ)) P := (integrable_const _).indicator₀ mU
  have jA : Integrable (A.indicator fun _ => |g-η| *(t:ℝ)) P := (integrable_const _).indicator₀ mA
  have hle := integral_mono_ae (((integrable_const ((g-η)*t)).add jU).sub jA) hm (by
    filter_upwards [score_nonneg hρ h 0 (initialWindow t) side u] with ω e
    change (g-η)*t + U.indicator (fun _ => ε*(t:ℝ)) ω - A.indicator (fun _ => |g-η| *(t:ℝ)) ω ≤
      scoreIn ρ N side u t ω
    have e' : 0 ≤ scoreIn ρ N side u t ω := e
    have hp : 0 ≤ |g-η| *(t:ℝ) := by positivity
    have hq := mul_le_mul_of_nonneg_right (le_abs_self (g-η)) ht'.le
    have h₁ := mul_pos hη ht'
    have h₂ := mul_pos hε ht'
    by_cases hU : ω ∈ U
    · have hU' : (g+ε)*t ≤ scoreIn ρ N side u t ω := hU
      have hA : ω ∉ A := fun hA => by
        have hA' : scoreIn ρ N side u t ω ≤ (g-η)*t := hA
        nlinarith
      rw [indicator_of_mem hU,indicator_of_notMem hA]
      nlinarith
    · rw [indicator_of_notMem hU]
      by_cases hA : ω ∈ A
      · rw [indicator_of_mem hA]
        linarith
      · rw [indicator_of_notMem hA]
        have := not_le.mp (show ¬ scoreIn ρ N side u t ω ≤ (g-η)*t from hA)
        linarith)
  have hb : fieldMean ρ P N side 0 t u ≤ g*t :=
    (div_le_iff₀ ht').mp (hg.1 (mem_image_of_mem _ ht0))
  have i₁ : Integrable (fun ω => (g-η)*t + U.indicator (fun _ => ε*(t:ℝ)) ω) P :=
    (integrable_const _).add jU
  have e : ∫ ω, ((g-η)*t + U.indicator (fun _ => ε*(t:ℝ)) ω -
      A.indicator (fun _ => |g-η| *(t:ℝ)) ω) ∂P =
      (g-η)*t + P.real U * (ε*t) - P.real A * (|g-η| *t) := by
    rw [integral_sub i₁ jA,integral_add (integrable_const _) jU,iU,iA]
    simp
  have key := (e.symm.trans_le hle).trans hb
  have h₁ : P.real U * ε ≤ η + |g-η| * P.real A := by
    have : (P.real U * ε) * t ≤ (η + |g-η| * P.real A) * t := by nlinarith
    exact le_of_mul_le_mul_right this ht'
  have h₂ : |g-η| * P.real A < ε*δ/4 := ht
  have h₃ : P.real U * ε < δ*ε := by
    simp only [η] at h₁
    nlinarith [mul_pos hε hδ]
  exact lt_of_mul_lt_mul_right h₃ hε.le

end TetrominoDeposition.Sh.Anchor

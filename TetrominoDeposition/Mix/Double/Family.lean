/-
Le Chen. L:mix-double: moments and small covariance errors along a family
of probability spaces. The family is indexed by any type with a filter and a time T i, so a
bound that holds eventually along the filter has one constant for all indices with a large
time. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ResponseTarget
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Mix.Double

section Fixed

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {g h x y : Ω → ℝ} {C : ℝ}

lemma second_variance [IsProbabilityMeasure ν] (hy : AEMeasurable y ν)
    (h : Integrable (fun w => |y w| ^ 2) ν ∧ (∫ w, |y w| ^ 2 ∂ν) ≤ C) :
    MemLp y 2 ν ∧ variance y ν ≤ C := by
  simp only [sq_abs] at h
  exact ⟨(memLp_two_iff_integrable_sq hy.aestronglyMeasurable).mpr h.1,
    (variance_le_expectation_sq hy.aestronglyMeasurable).trans h.2⟩

lemma fourth_variance [IsProbabilityMeasure ν] (hy : AEMeasurable y ν)
    (h : Integrable (fun w => |y w| ^ 4) ν ∧ (∫ w, |y w| ^ 4 ∂ν) ≤ C) :
    MemLp (fun w => y w ^ 2) 2 ν ∧ variance (fun w => y w ^ 2) ν ≤ C := by
  apply second_variance (hy.pow_const (2 : ℕ))
  have he (w) : |y w ^ 2| ^ 2 = |y w| ^ 4 := by rw [abs_pow, ← pow_mul]
  simp_rw [he]
  exact h

/-- Test the two signs of the covariance by the variances of a h ± y. -/
lemma weighted_error [IsProbabilityMeasure ν] (hg : MemLp g 2 ν) (hh : MemLp h 2 ν)
    (hy : MemLp y 2 ν) {a : ℝ} (ha : 0 ≤ a) :
    a * |covariance g y ν - covariance (fun w => g w - h w) y ν| ≤
      a ^ 2 * variance h ν + variance y ν := by
  rw [covariance_fun_sub_left hg hh hy, sub_sub_cancel]
  have hp := variance_nonneg (a • h + y) ν
  have hm := variance_nonneg (a • h - y) ν
  rw [variance_add (hh.const_smul a) hy, variance_smul, covariance_smul_left] at hp
  rw [variance_sub (hh.const_smul a) hy, variance_smul, covariance_smul_left] at hm
  rw [show a * |covariance h y ν| = |a * covariance h y ν| by rw [abs_mul, abs_of_nonneg ha],
    abs_le]
  constructor <;> linarith only [hp, hm]

/-- Pay for the difference and the sum separately using their fourth moments. -/
lemma square_variance [IsProbabilityMeasure ν] (a : ℝ) (hx : MemLp (fun w => x w ^ 2) 2 ν)
    (hy : MemLp (fun w => y w ^ 2) 2 ν)
    (hd : Integrable (fun w => |x w - y w| ^ 4) ν)
    (hs : Integrable (fun w => |x w + y w| ^ 4) ν) :
    a ^ 2 * variance (fun w => x w ^ 2 - y w ^ 2) ν ≤
      a ^ 4 * (∫ w, |x w - y w| ^ 4 ∂ν) + ∫ w, |x w + y w| ^ 4 ∂ν := by
  have h : MemLp (fun w => x w ^ 2 - y w ^ 2) 2 ν := hx.sub hy
  refine (mul_le_mul_of_nonneg_left (variance_le_expectation_sq h.aestronglyMeasurable)
    (sq_nonneg a)).trans ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hd.const_mul _) hs]
  apply integral_mono (h.integrable_sq.const_mul _) ((hd.const_mul _).add hs)
  intro w
  have hf (u : ℝ) : |u| ^ 4 = u ^ 4 := by rw [show 4 = 2 * 2 by decide, pow_mul, sq_abs, pow_mul]
  simp only [Pi.add_apply, hf]
  linarith only [sq_nonneg ((a * (x w - y w)) ^ 2 - (x w + y w) ^ 2),
    sq_nonneg (a * (x w ^ 2 - y w ^ 2))]

lemma square_error_bound [IsProbabilityMeasure ν] {a : ℝ} (ha : 0 ≤ a)
    (hx : MemLp (fun w => x w ^ 2) 2 ν) (hy : MemLp (fun w => y w ^ 2) 2 ν)
    (hg : MemLp g 2 ν) (hd : Integrable (fun w => |x w - y w| ^ 4) ν)
    (hs : Integrable (fun w => |x w + y w| ^ 4) ν) :
    a * |covariance g (fun w => x w ^ 2) ν - covariance g (fun w => y w ^ 2) ν| ≤
      a ^ 4 * (∫ w, |x w - y w| ^ 4 ∂ν) + (∫ w, |x w + y w| ^ 4 ∂ν) + variance g ν := by
  have h := weighted_error hx (hx.sub hy) hg ha
  simp only [Pi.sub_apply, sub_sub_cancel] at h
  rw [covariance_comm g, covariance_comm g]
  exact h.trans (add_le_add_left (square_variance a hx hy hd hs) _)

end Fixed

variable {ι : Type*} {l : Filter ι} {T : ι → ℕ} {b u v : ι → ℝ} {ε : ℝ}

/-- Absolute errors in the original units, below every power of the time. -/
def Negligible (l : Filter ι) (T : ι → ℕ) (f : ι → ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, |f i| ≤ C * (T i : ℝ) ^ (-M)

/-- The scale lies between one and the time. -/
def Between (l : Filter ι) (T : ι → ℕ) (b : ι → ℝ) : Prop := ∀ᶠ i in l, 1 ≤ b i ∧ b i ≤ T i

def size (T : ι → ℕ) (b : ι → ℝ) (ε : ℝ) (i : ι) : ℝ := (T i : ℝ) ^ (ε / 2) * b i

/-- One radius for both ages. -/
def radius (T : ι → ℕ) (b : ι → ℝ) (ε : ℝ) (i : ι) : ℕ := ⌈(T i : ℝ) ^ ε * b i ^ 2⌉₊

/-- The factor two allows rounding the radius upwards. -/
def Below (l : Filter ι) (u v : ι → ℝ) : Prop := ∀ᶠ i in l, 0 ≤ u i ∧ u i ≤ 2 * v i

lemma size_one (he : 0 < ε) {i : ι} (h : 1 ≤ b i ∧ b i ≤ T i) :
    1 ≤ b i ∧ b i ≤ size T b ε i ∧ (1 : ℝ) ≤ T i :=
  ⟨h.1, le_mul_of_one_le_left (zero_le_one.trans h.1)
    (Real.one_le_rpow (h.1.trans h.2) (half_pos he).le), h.1.trans h.2⟩

lemma below_scale (he : 0 < ε) (hb : Between l T b) : Below l b (size T b ε) :=
  hb.mono fun i h => by
    have := size_one he h
    constructor <;> linarith [this.1, this.2.1]

lemma below_one (he : 0 < ε) (hb : Between l T b) : Below l (fun _ => 1) (size T b ε) :=
  hb.mono fun i h => by
    have := size_one he h
    constructor <;> linarith [this.1, this.2.1]

lemma below_root (he : 0 < ε) (hb : Between l T b) :
    Below l (fun i => Real.sqrt (radius T b ε i)) (size T b ε) :=
  hb.mono fun i h => by
    obtain ⟨h₀, h₁, -⟩ := size_one he h
    have h₂ := h₀.trans h₁
    have hsq : size T b ε i ^ 2 = (T i : ℝ) ^ ε * b i ^ 2 := by
      rw [size, mul_pow, ← Real.rpow_mul_natCast (by positivity)]
      norm_num
    have hr : (radius T b ε i : ℝ) < size T b ε i ^ 2 + 1 := by
      rw [radius, ← hsq]
      exact Nat.ceil_lt_add_one (sq_nonneg _)
    exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩⟩

lemma below_power (he : 0 < ε) (hb : Between l T b) {L : ℝ} (hL : 0 < L) :
    Below l (fun i => (T i : ℝ) ^ (-L)) (size T b ε) :=
  hb.mono fun i h => by
    obtain ⟨h₀, h₁, h₂⟩ := size_one he h
    exact ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
      (Real.rpow_le_one_of_one_le_of_nonpos h₂ (by linarith)).trans (by linarith)⟩

lemma size_fourth {i : ι} (hb : 1 ≤ b i) (hn : b i ≤ T i) :
    size T b ε i ^ 4 ≤ (T i : ℝ) ^ ((ε / 2 + 1) * 4) := by
  have hp : (0 : ℝ) < T i := zero_lt_one.trans_le (hb.trans hn)
  have h : size T b ε i ≤ (T i : ℝ) ^ (ε / 2 + 1) := by
    rw [Real.rpow_add hp, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hp.le _)
  have hs : 0 ≤ size T b ε i :=
    mul_nonneg (Real.rpow_nonneg hp.le _) (zero_le_one.trans hb)
  convert pow_le_pow_left₀ hs h 4 using 1
  rw [← Real.rpow_mul_natCast hp.le]
  norm_num

variable {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {f g h x y : ∀ i, Ω i → ℝ}

/-- Every absolute moment of f is of the order of the same power of u. Each order has its own
constant and its own first time. -/
def Growth (l : Filter ι) (μ : ∀ i, Measure (Ω i)) (u : ι → ℝ) (f : ∀ i, Ω i → ℝ) : Prop :=
  (∀ i, AEMeasurable (f i) (μ i)) ∧ ∀ q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l,
    Integrable (fun w => |f i w| ^ q) (μ i) ∧ (∫ w, |f i w| ^ q ∂μ i) ≤ C * u i ^ q

lemma Growth.mono (hf : Growth l μ u f) (hu : Below l u v) : Growth l μ v f := by
  refine ⟨hf.1, fun q hq => ?_⟩
  obtain ⟨C, hC, hc⟩ := hf.2 q hq
  refine ⟨C * 2 ^ q, by positivity, ?_⟩
  filter_upwards [hc, hu] with i hn hv
  refine ⟨hn.1, hn.2.trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.1 hv.2 q) hC.le

lemma Growth.add (hf : Growth l μ u f) (hg : Growth l μ u g) :
    Growth l μ u (fun i w => f i w + g i w) := by
  refine ⟨fun i => (hf.1 i).add (hg.1 i), fun q hq => ?_⟩
  obtain ⟨A, hA, ha⟩ := hf.2 q hq
  obtain ⟨B, hB, hb⟩ := hg.2 q hq
  refine ⟨2 ^ (q - 1) * (A + B), by positivity, ?_⟩
  filter_upwards [ha, hb] with i ha hb
  have hle (w : Ω i) : |f i w + g i w| ^ q ≤ 2 ^ (q - 1) * (|f i w| ^ q + |g i w| ^ q) :=
    (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) q).trans
      (add_pow_le (abs_nonneg _) (abs_nonneg _) q)
  have hp : Integrable (fun w => 2 ^ (q - 1) * (|f i w| ^ q + |g i w| ^ q)) (μ i) :=
    (ha.1.add hb.1).const_mul _
  have hi : Integrable (fun w => |f i w + g i w| ^ q) (μ i) :=
    hp.mono_nonneg ((continuous_abs.measurable.comp_aemeasurable
      ((hf.1 i).add (hg.1 i))).pow_const q).aestronglyMeasurable
      (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hle)
  refine ⟨hi, (integral_mono hi hp hle).trans ?_⟩
  rw [integral_const_mul, integral_add ha.1 hb.1, mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add ha.2 hb.2) (by positivity)

lemma Growth.sub (hf : Growth l μ u f) (hg : Growth l μ u g) :
    Growth l μ u (fun i w => f i w - g i w) := by
  have hn : Growth l μ u (fun i w => -g i w) := by
    refine ⟨fun i => (hg.1 i).neg, ?_⟩
    simpa only [abs_neg] using hg.2
  simpa only [sub_eq_add_neg] using hf.add hn

lemma Growth.congr (hf : Growth l μ u f) (h : ∀ i, f i =ᵐ[μ i] g i) : Growth l μ u g := by
  refine ⟨fun i => (hf.1 i).congr (h i), fun q hq => ?_⟩
  obtain ⟨C, hC, hc⟩ := hf.2 q hq
  refine ⟨C, hC, hc.mono fun i hi => ?_⟩
  have e : (fun w => |f i w| ^ q) =ᵐ[μ i] fun w => |g i w| ^ q :=
    (h i).mono fun w hw => by simp only [hw]
  exact ⟨hi.1.congr e, (integral_congr_ae e).symm.trans_le hi.2⟩

/-- A smaller observable inherits the moments. -/
lemma Growth.smaller (hf : Growth l μ u f) (hg : ∀ i, AEMeasurable (g i) (μ i))
    (h : ∀ i, ∀ᵐ w ∂μ i, |g i w| ≤ |f i w|) : Growth l μ u g := by
  refine ⟨hg, fun q hq => ?_⟩
  obtain ⟨C, hC, hc⟩ := hf.2 q hq
  refine ⟨C, hC, hc.mono fun i hi => ?_⟩
  have hle : ∀ᵐ w ∂μ i, |g i w| ^ q ≤ |f i w| ^ q :=
    (h i).mono fun w hw => pow_le_pow_left₀ (abs_nonneg _) hw q
  have hj : Integrable (fun w => |g i w| ^ q) (μ i) :=
    hi.1.mono_nonneg ((continuous_abs.measurable.comp_aemeasurable
      (hg i)).pow_const q).aestronglyMeasurable
      (Eventually.of_forall fun _ => by positivity) hle
  exact ⟨hj, (integral_mono_ae hj hi.1 hle).trans hi.2⟩

variable [∀ i, IsProbabilityMeasure (μ i)]

lemma Growth.second (hf : Growth l μ u f) : ∀ᶠ i in l, MemLp (f i) 2 (μ i) := by
  obtain ⟨_, _, h⟩ := hf.2 2 (by decide)
  exact h.mono fun i hn => (second_variance (hf.1 i) hn).1

lemma Growth.fourth (hf : Growth l μ u f) :
    ∀ᶠ i in l, MemLp (fun w => f i w ^ 2) 2 (μ i) := by
  obtain ⟨_, _, h⟩ := hf.2 4 (by decide)
  exact h.mono fun i hn => (fourth_variance (hf.1 i) hn).1

/-- The cost can absorb any requested inverse power after paying for the fourth moment of the
squared observable. All estimates are in the original units. -/
lemma loss_error (he : 0 < ε) (hb : Between l T b)
    (hg : Growth l μ (size T b ε) g) (hy : Growth l μ (size T b ε) y)
    (hh : ∀ L : ℝ, 0 < L → Growth l μ (fun i => (T i : ℝ) ^ (-L)) h) :
    Negligible l T (fun i =>
      covariance (g i) (fun w => y i w ^ 2) (μ i) -
        covariance (fun w => g i w - h i w) (fun w => y i w ^ 2) (μ i)) := by
  intro M hM
  let k := (ε / 2 + 1) * 4
  let L := M + k
  have hk : 0 < k := by unfold k; positivity
  have hL : 0 < L := add_pos hM hk
  obtain ⟨A, hA, ha⟩ := (hh L hL).2 2 (by decide)
  obtain ⟨C, hC, hc⟩ := hy.2 4 (by decide)
  refine ⟨A + C, add_pos hA hC, ?_⟩
  filter_upwards [ha, hc, hg.second, hb] with i ha hc hd hb
  have ht : (1 : ℝ) ≤ T i := hb.1.trans hb.2
  have hp : (0 : ℝ) < T i := zero_lt_one.trans_le ht
  have ha' := second_variance ((hh L hL).1 i) ha
  have hc' := fourth_variance (hy.1 i) hc
  have hpow : 0 < (T i : ℝ) ^ L := Real.rpow_pos_of_pos hp _
  have hh : ((T i : ℝ) ^ L) ^ 2 * variance (h i) (μ i) ≤ A := by
    refine (mul_le_mul_of_nonneg_left ha'.2 (sq_nonneg ((T i : ℝ) ^ L))).trans ?_
    rw [Real.rpow_neg hp.le]
    exact le_of_eq (by field_simp)
  apply (mul_le_mul_iff_right₀ hpow).mp
  refine (weighted_error hd ha'.1 hc'.1 hpow.le).trans ?_
  calc
    _ ≤ A + C * (T i : ℝ) ^ k :=
      add_le_add hh (hc'.2.trans (mul_le_mul_of_nonneg_left (size_fourth hb.1 hb.2) hC.le))
    _ ≤ (A + C) * (T i : ℝ) ^ k := by
      rw [add_mul]
      exact add_le_add_left (le_mul_of_one_le_right hA.le (Real.one_le_rpow ht hk.le)) _
    _ = (T i : ℝ) ^ L * ((A + C) * (T i : ℝ) ^ (-M)) := by
      rw [mul_left_comm, ← Real.rpow_add hp, show L + -M = k by unfold L; ring]

/-- The sum has ordinary polynomial growth. The difference absorbs both that loss of powers and
any inverse power requested in the output. -/
lemma square_error (he : 0 < ε) (hb : Between l T b)
    (hg : Growth l μ (size T b ε) g) (hx : Growth l μ (size T b ε) x)
    (hy : Growth l μ (size T b ε) y)
    (hd : ∀ L : ℝ, 0 < L → Growth l μ (fun i => (T i : ℝ) ^ (-L)) (fun i w => x i w - y i w)) :
    Negligible l T (fun i =>
      covariance (g i) (fun w => x i w ^ 2) (μ i) -
        covariance (g i) (fun w => y i w ^ 2) (μ i)) := by
  intro M hM
  let k := (ε / 2 + 1) * 4
  let L := M + k
  have hk : 0 < k := by unfold k; positivity
  have hL : 0 < L := add_pos hM hk
  obtain ⟨A, hA, ha⟩ := (hd L hL).2 4 (by decide)
  obtain ⟨B, hB, hb'⟩ := (hx.add hy).2 4 (by decide)
  obtain ⟨C, hC, hc⟩ := hg.2 2 (by decide)
  refine ⟨A + B + C, by positivity, ?_⟩
  filter_upwards [ha, hb', hc, hb, hx.fourth, hy.fourth] with i ha hb' hc hb hx hy
  have h₁ : (1 : ℝ) ≤ T i := hb.1.trans hb.2
  have hp : (0 : ℝ) < T i := zero_lt_one.trans_le h₁
  have hpow : 0 < (T i : ℝ) ^ L := Real.rpow_pos_of_pos hp _
  have h₀ : 1 ≤ size T b ε i := (size_one he hb).1.trans (size_one he hb).2.1
  have h₂ : size T b ε i ^ 2 ≤ (T i : ℝ) ^ k :=
    (pow_le_pow_right₀ h₀ (show 2 ≤ 4 by decide)).trans (size_fourth hb.1 hb.2)
  have hv := second_variance (hg.1 i) hc
  have hsmall : ((T i : ℝ) ^ L) ^ 4 * (∫ w, |x i w - y i w| ^ 4 ∂μ i) ≤ A := by
    refine (mul_le_mul_of_nonneg_left ha.2 (by positivity)).trans ?_
    rw [Real.rpow_neg hp.le]
    exact le_of_eq (by field_simp)
  apply (mul_le_mul_iff_right₀ hpow).mp
  refine (square_error_bound hpow.le hx hy hv.1 ha.1 hb'.1).trans ?_
  calc
    _ ≤ A + B * (T i : ℝ) ^ k + C * (T i : ℝ) ^ k :=
      add_le_add (add_le_add hsmall
        (hb'.2.trans (mul_le_mul_of_nonneg_left (size_fourth hb.1 hb.2) hB.le)))
        (hv.2.trans (mul_le_mul_of_nonneg_left h₂ hC.le))
    _ ≤ (A + B + C) * (T i : ℝ) ^ k := by
      rw [add_mul, add_mul]
      gcongr
      exact le_mul_of_one_le_right hA.le (Real.one_le_rpow h₁ hk.le)
    _ = (T i : ℝ) ^ L * ((A + B + C) * (T i : ℝ) ^ (-M)) := by
      rw [mul_left_comm, ← Real.rpow_add hp, show L + -M = k by unfold L; ring]

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma Negligible.add {f g : ι → ℝ} (hf : Negligible l T f) (hg : Negligible l T g) :
    Negligible l T (fun i => f i + g i) := by
  intro M hM
  obtain ⟨A, hA, ha⟩ := hf M hM
  obtain ⟨B, hB, hb⟩ := hg M hM
  refine ⟨A + B, by positivity, ?_⟩
  filter_upwards [ha, hb] with i ha hb
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

lemma Negligible.congr {f g : ι → ℝ} (hf : Negligible l T f) (h : ∀ᶠ i in l, f i = g i) :
    Negligible l T g := by
  intro M hM
  obtain ⟨A, hA, ha⟩ := hf M hM
  exact ⟨A, hA, (ha.and h).mono fun i hi => hi.2 ▸ hi.1⟩

lemma Negligible.neg {f : ι → ℝ} (hf : Negligible l T f) : Negligible l T (fun i => -f i) := by
  intro M hM
  obtain ⟨A, hA, ha⟩ := hf M hM
  exact ⟨A, hA, ha.mono fun i hi => by rwa [abs_neg]⟩

end TetrominoDeposition.Mix.Double

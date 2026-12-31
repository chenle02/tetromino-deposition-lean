/-
Le Chen. T:goe-flat: averages of tests of the increments over disjoint blocks, for a
Brownian path with a drift that is constant on a long interval, and the change of measure that
makes this drift. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.BrownianLineTarget
public import TetrominoDeposition.Goe.Supply.SiteMean
import TetrominoDeposition.Goe.DefinitionsAgree
import TetrominoDeposition.Goe.Line.Drift
import TetrominoDeposition.Goe.Line.Small
import TetrominoDeposition.Goe.Jump.Brownian
import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe.Drift

/-! ### Averages of independent variables -/

/-- The mean distance of an average of N independent variables in [0,1] from their mean. -/
theorem average_close {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {N : ℕ} (hN : 0 < N) {X : Fin N → S → ℝ} (mX : ∀ i, Measurable (X i))
    (h01 : ∀ i s, X i s ∈ Icc (0 : ℝ) 1) (ind : iIndepFun X Q) {m : ℝ}
    (hm : ∀ i, ∫ s, X i s ∂Q = m) :
    ∫⁻ s, ENNReal.ofReal |(∑ i, X i s) / N - m| ∂Q ≤ ENNReal.ofReal (1 / √N) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have r0 : 0 < √(N : ℝ) := Real.sqrt_pos.2 N0
  have rr : √(N : ℝ) * √N = N := Real.mul_self_sqrt N0.le
  have l2 (i : Fin N) : MemLp (X i) 2 Q :=
    MemLp.of_bound (mX i).aestronglyMeasurable 1 (.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h01 i s).1]; exact (h01 i s).2)
  set Z : S → ℝ := fun s => ∑ i, X i s with hZ
  have eZ : Z = ∑ i, X i := by ext s; simp [hZ]
  have lZ : MemLp Z 2 Q := by rw [eZ]; exact memLp_finsetSum' _ fun i _ => l2 i
  have iZ : Integrable Z Q := lZ.integrable one_le_two
  have mean : ∫ s, Z s ∂Q = N * m := by
    rw [hZ, integral_finsetSum _ fun i _ => (l2 i).integrable one_le_two]
    simp [hm]
  have var : ∫ s, (Z s - N * m) ^ 2 ∂Q ≤ N / 4 := by
    have v : variance Z Q = ∑ i, variance (X i) Q := by
      rw [eZ, IndepFun.variance_sum (fun i _ => l2 i) fun i _ j _ hij => ind.indepFun hij]
    have b (i : Fin N) : variance (X i) Q ≤ 1 / 4 := by
      refine (variance_le_sq_of_bounded (a := 0) (b := 1) (.of_forall (h01 i))
        (mX i).aemeasurable).trans (le_of_eq (by norm_num))
    rw [variance_eq_integral lZ.aemeasurable, mean] at v
    rw [v]
    refine (Finset.sum_le_sum fun i _ => b i).trans (le_of_eq ?_)
    simp; ring
  have i2 : Integrable (fun s => (Z s - N * m) ^ 2) Q := (lZ.sub (memLp_const _)).integrable_sq
  have pt (s : S) : |Z s / N - m| ≤ √N / (2 * N ^ 2) * (Z s - N * m) ^ 2 + 1 / (2 * √N) := by
    have e : Z s / N - m = (Z s - N * m) / N := by field_simp
    rw [e, abs_div, abs_of_pos N0, ← sq_abs (Z s - N * m)]
    set y := |Z s - N * m|
    have key : √N / (2 * N ^ 2) * y ^ 2 + 1 / (2 * √N) - y / N =
        √N / (2 * N ^ 2) * (y - √N) ^ 2 := by
      field_simp
      nlinarith
    have : 0 ≤ √N / (2 * N ^ 2) * (y - √N) ^ 2 := by positivity
    linarith
  refine (lintegral_mono fun s => ENNReal.ofReal_le_ofReal (pt s)).trans ?_
  have i3 : Integrable (fun s => √N / (2 * (N : ℝ) ^ 2) * (Z s - N * m) ^ 2 + 1 / (2 * √N)) Q :=
    (i2.const_mul _).add (integrable_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal i3 (.of_forall fun s => by
    simp only [Pi.zero_apply]; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add (i2.const_mul _) (integrable_const _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  have s1 : √N / (2 * (N : ℝ) ^ 2) * ∫ s, (Z s - N * m) ^ 2 ∂Q ≤ √N / (2 * N ^ 2) * (N / 4) := by
    gcongr
  have s2 : √N / (2 * (N : ℝ) ^ 2) * (N / 4) = 1 / (8 * √N) := by
    field_simp
    nlinarith
  have s3 : 1 / (8 * √(N : ℝ)) + 1 / (2 * √N) ≤ 1 / √N := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) r0]
    nlinarith [mul_pos r0 r0, mul_pos (mul_pos r0 r0) r0]
  linarith

/-! ### Tests of the increments -/

/-- The indicator that the increments from the centre c, at the sites x + c, lie in E. -/
def test (I : Finset ℝ) (E : Set (I → ℝ)) (c : ℝ) (Y : ℝ → ℝ) : ℝ :=
  E.indicator (fun _ => 1) fun x : I => Y (x + c) - Y c

variable {I : Finset ℝ} {E : Set (I → ℝ)}

lemma test_meas (hE : MeasurableSet E) (c : ℝ) : Measurable (test I E c) :=
  (measurable_const.indicator hE).comp (measurable_pi_iff.2 fun x : I =>
    (measurable_pi_apply ((x : ℝ) + c)).sub (measurable_pi_apply c))

lemma test_mem (c : ℝ) (Y : ℝ → ℝ) : test I E c Y ∈ Icc (0 : ℝ) 1 := by
  unfold test
  by_cases h : (fun x : I => Y (x + c) - Y c) ∈ E
  · rw [indicator_of_mem h]; exact ⟨zero_le_one, le_rfl⟩
  · rw [indicator_of_notMem h]; exact ⟨le_rfl, zero_le_one⟩

lemma test_congr {c c' : ℝ} {Y Y' : ℝ → ℝ} (h : ∀ x ∈ I, Y (x + c) - Y c = Y' (x + c') - Y' c') :
    test I E c Y = test I E c' Y' := by
  unfold test
  congr 1
  ext x
  exact h x x.2

/-- The average over N blocks of length 2w. -/
def avg (I : Finset ℝ) (E : Set (I → ℝ)) (w : ℝ) (N : ℕ) (Y : ℝ → ℝ) : ℝ :=
  (∑ i : Fin N, test I E ((i : ℕ) * (2 * w)) Y) / N

lemma avg_meas (hE : MeasurableSet E) (w : ℝ) (N : ℕ) : Measurable (avg I E w N) :=
  (Finset.measurable_sum _ fun _ _ => test_meas hE _).div_const _

lemma avg_mem (w : ℝ) (N : ℕ) (Y : ℝ → ℝ) : avg I E w N Y ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => (test_mem _ _).1) N.cast_nonneg
  · refine div_le_one_of_le₀ ?_ N.cast_nonneg
    refine (Finset.sum_le_sum fun _ _ => (test_mem _ _).2).trans (by simp)

/-! ### The drift on a long interval -/

variable {S : Type} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q] {V : ℝ≥0}
  {B : S → ℝ → ℝ}

/-- The drift p on [a,b], constant outside, zero at zero. -/
def ramp (p a b x : ℝ) : ℝ := p * (clampTo a b x - clampTo a b 0)

lemma ramp_eq {p a b x : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hx : x ∈ Icc a b) :
    ramp p a b x = p * x := by
  unfold ramp clampTo
  rw [min_eq_right hx.2, max_eq_right hx.1, min_eq_right hb, max_eq_right ha, sub_zero]

lemma ramp_lip (p a b : ℝ) : LipschitzWith ‖p‖₊ (ramp p a b) := by
  have c : LipschitzWith 1 (clampTo a b) := (LipschitzWith.id.const_min b).const_max a
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := c.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
  rw [Real.dist_eq, Real.dist_eq, ramp, ramp, ← mul_sub, sub_sub_sub_cancel_right, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg p)

omit [IsProbabilityMeasure Q] in
lemma value_meas (hB : LineBrownian Q V B) (x : ℝ) : Measurable fun s => B s x :=
  (measurable_pi_apply x).comp hB.measurable

omit [IsProbabilityMeasure Q] in
lemma drift_meas (hB : LineBrownian Q V B) (g : ℝ → ℝ) : Measurable fun s x => B s x + g x :=
  measurable_pi_iff.2 fun x => (value_meas hB x).add_const _

lemma weight_meas (V : ℝ≥0) (p a b : ℝ) :
    Measurable fun H : ℝ → ℝ => ENNReal.ofReal (driftWeight V p a b H) := by
  unfold driftWeight
  have m1 : Measurable fun H : ℝ → ℝ => H b := measurable_pi_apply b
  have m2 : Measurable fun H : ℝ → ℝ => H a := measurable_pi_apply a
  fun_prop

/-- **The change of measure.** -/
theorem tilt (dr : LineDrift) (hV : 0 < V) (hB : LineBrownian Q V B) (p : ℝ) {a b : ℝ}
    (hab : a ≤ b) {Φ : (ℝ → ℝ) → ℝ≥0∞} (mΦ : Measurable Φ) :
    ∫⁻ s, Φ (fun x => B s x + ramp p a b x) ∂Q =
      ∫⁻ s, ENNReal.ofReal (driftWeight V p a b (B s)) * Φ (B s) ∂Q := by
  have h := dr S Q V B hV hB p a b hab
  have w := (weight_meas V p a b).comp hB.measurable
  rw [← lintegral_map mΦ (drift_meas hB (ramp p a b))]
  change ∫⁻ y, Φ y ∂(Q.map fun σ x => B σ x + p * (clampTo a b x - clampTo a b 0)) = _
  rw [← h, lintegral_map mΦ hB.measurable]
  exact lintegral_withDensity_eq_lintegral_mul _ w (mΦ.comp hB.measurable)

/-- **Independent blocks**: under the drift on a long interval the average is close to the test
of the motion with drift p. -/
theorem blocks_close (hV : 0 < V) (hB : LineBrownian Q V B) (hE : MeasurableSet E) (p : ℝ)
    {w : ℝ} (hw : 0 < w) (hI : ∀ x ∈ I, |x| ≤ w) {N : ℕ} (hN : 0 < N) {a b : ℝ} (ha : a ≤ -w)
    (hb : N * (2 * w) ≤ b) :
    ∫⁻ s, ENNReal.ofReal |avg I E w N (fun x => B s x + ramp p a b x) -
      ∫ s, test I E 0 (fun x => B s x + p * x) ∂Q| ∂Q ≤ ENNReal.ofReal (1 / √N) := by
  have V0 : (0 : ℝ) < V := by exact_mod_cast hV
  set l : ℝ := √(2 / V) with hl
  have l0 : 0 < l := Real.sqrt_pos.2 (by positivity)
  have l2 : l ^ 2 = 2 / V := Real.sq_sqrt (by positivity)
  have hB' : TwoSidedMotion Q fun s x => l * B s x :=
    twoSidedMotion_iff.2 (Line.line_scale hB (by rw [l2]; push_cast; field_simp))
  let c (i : Fin N) : ℝ := (i : ℕ) * (2 * w)
  let W (i : Fin N) : Set ℝ := Icc (c i - w) (c i + w)
  have c0 (i : Fin N) : 0 ≤ c i := by positivity
  have cN (i : Fin N) : c i + 2 * w ≤ N * (2 * w) := by
    have : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i.2
    calc c i + 2 * w = ((i : ℕ) + 1 : ℝ) * (2 * w) := by simp only [c]; ring
      _ ≤ _ := by gcongr
  have b0 : 0 ≤ b := le_trans (by positivity) hb
  have inW (i : Fin N) {x : ℝ} (hx : x ∈ I) : x + c i ∈ W i := by
    have := abs_le.1 (hI x hx)
    constructor <;> linarith
  have Wab (i : Fin N) {x : ℝ} (hx : x ∈ W i) : x ∈ Icc a b :=
    ⟨by linarith [hx.1, c0 i], by linarith [hx.2, cN i]⟩
  have cW (i : Fin N) : c i ∈ W i := ⟨by linarith, by linarith⟩
  have ind := Jump.blocks_independent hB' W c cW fun i j hij => by
    have step {i j : Fin N} (h : i < j) : ∀ x ∈ W i, ∀ y ∈ W j, x ≤ y := fun x hx y hy => by
      have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      have : c i + 2 * w ≤ c j := by
        calc c i + 2 * w = ((i : ℕ) + 1 : ℝ) * (2 * w) := by simp only [c]; ring
          _ ≤ _ := by simp only [c]; gcongr
      linarith [hx.2, hy.1]
    rcases lt_or_gt_of_ne hij with h | h
    · exact .inl (step h)
    · exact .inr fun x hx y hy => step h y hy x hx
  let f (i : Fin N) (v : W i → ℝ) : ℝ :=
    E.indicator (fun _ => 1) fun x : I => l⁻¹ * v ⟨x + c i, inW i x.2⟩ + p * x
  have mf (i : Fin N) : Measurable (f i) :=
    (measurable_const.indicator hE).comp (measurable_pi_iff.2 fun x : I =>
      ((measurable_pi_apply _).const_mul _).add_const _)
  have ind2 := ind.comp f mf
  have eX (i : Fin N) (s : S) : f i (fun x : W i => l * B s x - l * B s (c i)) =
      test I E (c i) (fun x => B s x + ramp p a b x) := by
    unfold test
    simp only [f]
    congr 1
    ext x
    rw [ramp_eq (by linarith) b0 (Wab i (inW i x.2)), ramp_eq (by linarith) b0 (Wab i (cW i))]
    field_simp
    ring
  have mean (i : Fin N) : ∫ s, test I E (c i) (fun x => B s x + ramp p a b x) ∂Q =
      ∫ s, test I E 0 (fun x => B s x + p * x) ∂Q := by
    have hs := Supply.line_shift hB (c i)
    have mΨ : Measurable fun H : ℝ → ℝ => test I E 0 fun x => H x + p * x :=
      (test_meas hE 0).comp (measurable_pi_iff.2 fun x => (measurable_pi_apply x).add_const _)
    have u := Line.line_unique hs hB
    have e1 := integral_map (φ := B) hB.measurable.aemeasurable
      (f := fun H : ℝ → ℝ => test I E 0 fun x => H x + p * x) mΨ.aestronglyMeasurable (μ := Q)
    have e2 := integral_map (φ := fun s z => B s (z + c i) - B s (c i)) hs.measurable.aemeasurable
      (f := fun H : ℝ → ℝ => test I E 0 fun x => H x + p * x) mΨ.aestronglyMeasurable (μ := Q)
    rw [← e1, ← u, e2]
    refine integral_congr_ae (.of_forall fun s => test_congr fun x hx => ?_)
    rw [ramp_eq (by linarith) b0 (Wab i (inW i hx)), ramp_eq (by linarith) b0 (Wab i (cW i))]
    simp only [add_zero, zero_add]
    ring
  refine average_close hN (fun i => (test_meas hE (c i)).comp (drift_meas hB (ramp p a b)))
    (fun i s => test_mem _ _) ?_ mean
  convert ind2 using 2 with i
  ext s
  exact (eX i s).symm

end TetrominoDeposition.Goe.Drift

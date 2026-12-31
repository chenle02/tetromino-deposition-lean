/-
Le Chen. Two-sided Brownian motion for the comparison step: it is a Gaussian process, its
increments on separated sets of sites are independent, and a density exp(Y - Var Y / 2) with Y
a linear combination of its values shifts the path by the covariance with Y. Book, Chapter 18
(the Gaussian densities).
-/
module

public import TetrominoDeposition.Goe.JumpTarget
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess
import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Jump

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {B : S → ℝ → ℝ}

/-! ### The shift of a Gaussian process -/

/-- One coordinate of a finite family, as a linear map. -/
def coord {T : Type} (I : Finset T) (t : T) (h : t ∈ I) : (I → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨t, h⟩

@[simp] lemma coord_apply {T : Type} (I : Finset T) (t : T) (h : t ∈ I) (x : I → ℝ) :
    coord I t h x = x ⟨t, h⟩ := rfl

/-- A Gaussian density with the exponent y - v/2 moves the centred normal law of variance v by v. -/
lemma gaussian_tilt {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).withDensity (fun y => ENNReal.ofReal (Real.exp (y - v / 2))) =
      (gaussianReal 0 v).map (· + (v : ℝ)) := by
  rw [gaussianReal_map_add_const, zero_add, gaussianReal_of_var_ne_zero _ hv,
    gaussianReal_of_var_ne_zero _ hv, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  ext y
  have v0 : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    gaussianPDFReal, gaussianPDFReal, mul_assoc, ← Real.exp_add]
  congr 3
  field_simp
  ring

/-- **The shift.** Under the density exp(Y - Var Y / 2) the process X has the law of X plus its
covariance with Y. -/
theorem shift_law {T : Type} {X : T → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ t, Measurable (X t))
    (hY : Measurable Y) (hG : IsGaussianProcess (Sum.elim X fun _ : Unit => Y) P)
    (h0 : ∫ ω, Y ω ∂P = 0) :
    (P.withDensity fun ω => ENNReal.ofReal (Real.exp (Y ω - variance Y P / 2))).map
      (fun ω t => X t ω) = P.map fun ω t => X t ω + cov[X t, Y; P] := by
  have := hG.isProbabilityMeasure
  have gY : HasGaussianLaw Y P := hG.hasGaussianLaw_eval (Sum.inr ())
  have mY : MemLp Y 2 P := gY.memLp_two
  have mX (t : T) : MemLp (X t) 2 P := (hG.hasGaussianLaw_eval (Sum.inl t)).memLp_two
  set v := variance Y P with hvd
  have cY : cov[Y, Y; P] = v := covariance_self hY.aemeasurable
  rcases (variance_nonneg Y P).eq_or_lt with hv | hv
  · have hv' : v = 0 := hv.symm
    have e : Y =ᵐ[P] 0 := by
      have : evariance Y P = 0 := by
        rw [← mY.ofReal_variance_eq, ← hvd, hv', ENNReal.ofReal_zero]
      filter_upwards [(evariance_eq_zero_iff hY.aemeasurable).1 this] with ω hω
      rw [hω, h0]; rfl
    have c0 (t : T) : cov[X t, Y; P] = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [e] with ω hω
      simp [hω, h0]
    have d : (fun ω => ENNReal.ofReal (Real.exp (Y ω - v / 2))) =ᵐ[P] 1 := by
      filter_upwards [e] with ω hω
      simp [hω, hv']
    rw [withDensity_congr_ae d, withDensity_one]
    simp [c0]
  -- the part of X that does not depend on Y
  set R : T → Ω → ℝ := fun t ω => X t ω - cov[X t, Y; P] / v * Y ω with hR
  have mR (t : T) : Measurable (R t) := (hX t).sub (hY.const_mul _)
  have gR : IsGaussianProcess (Sum.elim R fun _ : Unit => Y) P := by
    classical
    refine hG.of_isGaussianProcess fun s => ?_
    rcases s with t | u
    · exact ⟨{Sum.inl t, Sum.inr ()}, coord _ (Sum.inl t) (by simp) -
        (cov[X t, Y; P] / v) • coord _ (Sum.inr ()) (by simp), fun ω => by simp [hR]⟩
    · exact ⟨{Sum.inr ()}, coord _ (Sum.inr ()) (by simp), fun ω => by simp⟩
  have ind : IndepFun (fun ω t => R t ω) Y P := by
    have := gR.indepFun_of_covariance_eq_zero (fun t => (mR t).aemeasurable)
      (fun _ => hY.aemeasurable) fun t _ => by
        have : R t = X t - (cov[X t, Y; P] / v) • Y := by ext ω; simp [hR]
        rw [this, covariance_sub_left (mX t) (mY.const_smul _) mY, covariance_smul_left, cY,
          div_mul_cancel₀ _ (hv.ne' : v ≠ 0), sub_self]
    exact this.comp measurable_id (measurable_pi_apply ())
  have mRR : Measurable fun ω t => R t ω := measurable_pi_iff.2 mR
  have law : P.map Y = gaussianReal 0 v.toNNReal := by
    rw [gY.map_eq_gaussianReal, h0]
  have prod := (indepFun_iff_map_prod_eq_prod_map_map mRR.aemeasurable hY.aemeasurable).1 ind
  have v1 : (v.toNNReal : ℝ) = v := Real.coe_toNNReal _ hv.le
  have v2 : v.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  let d : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (y - v / 2))
  have md : Measurable d := by fun_prop
  let Φ : (T → ℝ) × ℝ → T → ℝ := fun q t => q.1 t + cov[X t, Y; P] / v * q.2
  have mΦ : Measurable Φ := by fun_prop
  have pair : Measurable fun ω => ((fun t => R t ω), Y ω) := mRR.prodMk hY
  have e1 : (P.withDensity fun ω => d (Y ω)).map (fun ω => ((fun t => R t ω), Y ω)) =
      (P.map fun ω t => R t ω).prod ((P.map Y).map (· + v)) := by
    have : (P.map Y).map (· + v) = (P.map Y).withDensity d := by
      have := gaussian_tilt v2
      rw [v1] at this
      rw [law, ← this]
    rw [this, prod_withDensity_right md, ← prod]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf pair, lintegral_withDensity_eq_lintegral_mul P (f := fun ω => d (Y ω))
      (g := fun ω => f ((fun t => R t ω), Y ω)) (md.comp hY) (hf.comp pair),
      lintegral_withDensity_eq_lintegral_mul _
      (f := fun z : (T → ℝ) × ℝ => d z.2) (md.comp measurable_snd) hf,
      lintegral_map (f := (fun z : (T → ℝ) × ℝ => d z.2) * f)
        ((md.comp measurable_snd).mul hf) pair]
    rfl
  have e2 : (P.map fun ω t => R t ω).prod ((P.map Y).map (· + v)) =
      P.map fun ω => ((fun t => R t ω), Y ω + v) := by
    rw [Measure.map_map (by fun_prop) hY]
    exact ((indepFun_iff_map_prod_eq_prod_map_map mRR.aemeasurable
      (hY.add_const v).aemeasurable).1
      (ind.comp measurable_id (measurable_id.add_const v))).symm
  have e3 := congrArg (Measure.map Φ) (e1.trans e2)
  rw [Measure.map_map mΦ pair, Measure.map_map mΦ (mRR.prodMk (hY.add_const v))] at e3
  convert e3 using 2
  · ext ω t
    simp [Φ, hR]
  · ext ω t
    have : cov[X t, Y; P] / v * v = cov[X t, Y; P] := div_mul_cancel₀ _ (hv.ne' : v ≠ 0)
    simp only [Φ, hR, comp_apply]
    linarith

/-! ### Brownian motion -/

lemma value_measurable (hB : TwoSidedMotion Q B) (x : ℝ) : Measurable fun σ => B σ x :=
  (measurable_pi_apply x).comp hB.measurable

/-- Brownian motion on the whole line is a Gaussian process. -/
theorem motion_gaussian (hB : TwoSidedMotion Q B) : IsGaussianProcess (fun x σ => B σ x) Q := by
  classical
  -- from any site r on, the increments from r are a Gaussian process
  have right (r : ℝ) : IsGaussianProcess (fun (x : Ici r) σ => B σ x - B σ r) Q := by
    refine HasIndepIncrements.isGaussianProcess (fun x => ?_) (.of_forall fun σ => ?_) ?_
    · exact (hB.gaussian r x x.2).hasGaussianLaw
    · change B σ r - B σ r = 0
      simp
    · intro n t ht
      have := hB.independent n (fun i => (t i : ℝ)) fun i j hij => ht hij
      simpa using this
  constructor
  intro I
  let r : ℝ := (insert 0 I).min' ⟨0, by simp⟩
  have hr (x : ℝ) (hx : x ∈ insert 0 I) : r ≤ x := Finset.min'_le _ _ hx
  let z : Ici r := ⟨0, hr 0 (by simp)⟩
  have key : IsGaussianProcess (fun (x : I) σ => B σ x) Q := by
    refine (right r).of_isGaussianProcess fun x => ?_
    let y : Ici r := ⟨x, hr x (by simp)⟩
    exact ⟨{y, z}, coord _ y (by simp) - coord _ z (by simp), fun σ => by
      simp [y, z, hB.pinned σ]⟩
  have := (key.hasGaussianLaw Finset.univ).map
    (ContinuousLinearMap.pi fun x : I => coord Finset.univ x (Finset.mem_univ x))
  exact this

/-- The increments have the centred normal law of variance 2 |y - x|. -/
lemma increment_law (hB : TwoSidedMotion Q B) (x y : ℝ) :
    HasLaw (fun σ => B σ y - B σ x) (gaussianReal 0 (2 * (|y - x|).toNNReal)) Q := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (by linarith)]
    exact hB.gaussian x y h
  · have := hB.gaussian y x h
    rw [abs_of_nonpos (by linarith), neg_sub]
    refine ⟨by have := value_measurable hB; fun_prop, ?_⟩
    have e : (fun σ => B σ y - B σ x) = (fun t : ℝ => -t) ∘ fun σ => B σ x - B σ y := by
      ext σ; simp
    rw [e, ← Measure.map_map (by fun_prop) (by have := value_measurable hB; fun_prop),
      this.map_eq, gaussianReal_map_neg, neg_zero]

lemma value_memLp (hB : TwoSidedMotion Q B) (x : ℝ) : MemLp (fun σ => B σ x) 2 Q :=
  ((motion_gaussian hB).hasGaussianLaw_eval x).memLp_two

lemma increment_variance (hB : TwoSidedMotion Q B) (x y : ℝ) :
    variance (fun σ => B σ y - B σ x) Q = 2 * |y - x| := by
  rw [(increment_law hB x y).variance_eq, variance_id_gaussianReal]
  simp

lemma value_mean (hB : TwoSidedMotion Q B) (x : ℝ) : ∫ σ, B σ x ∂Q = 0 := by
  have := (increment_law hB 0 x).integral_eq
  simpa [hB.pinned] using this

variable [IsProbabilityMeasure Q]

/-- The covariance of the values. -/
lemma value_cov (hB : TwoSidedMotion Q B) (x y : ℝ) :
    cov[fun σ => B σ x, fun σ => B σ y; Q] = |x| + |y| - |x - y| := by
  have h := variance_sub (value_memLp hB x) (value_memLp hB y)
  have e : (fun σ => B σ x) - (fun σ => B σ y) = fun σ => B σ x - B σ y := rfl
  have v (z : ℝ) : variance (fun σ => B σ z) Q = 2 * |z| := by
    simpa [hB.pinned] using increment_variance hB 0 z
  rw [e, increment_variance hB, v, v] at h
  linarith

/-- The covariance of two increments. -/
lemma increment_cov (hB : TwoSidedMotion Q B) (x y a b : ℝ) :
    cov[fun σ => B σ y - B σ x, fun σ => B σ b - B σ a; Q] =
      |y - a| + |x - b| - |y - b| - |x - a| := by
  have m := value_memLp hB
  have e (x y : ℝ) : (fun σ => B σ y - B σ x) = (fun σ => B σ y) - fun σ => B σ x := rfl
  rw [e, e, covariance_sub_left (m y) (m x) ((m b).sub (m a)),
    covariance_sub_right (m y) (m b) (m a), covariance_sub_right (m x) (m b) (m a)]
  simp only [value_cov hB]
  ring

/-- **Independent blocks.** On sets of sites that are separated in the order of the line, the
increments from a base point in each set are independent. -/
theorem blocks_independent (hB : TwoSidedMotion Q B) {ι : Type} (W : ι → Set ℝ) (c : ι → ℝ)
    (hc : ∀ i, c i ∈ W i)
    (sep : ∀ i j, i ≠ j → (∀ x ∈ W i, ∀ y ∈ W j, x ≤ y) ∨ ∀ x ∈ W i, ∀ y ∈ W j, y ≤ x) :
    iIndepFun (fun i σ (x : W i) => B σ x - B σ (c i)) Q := by
  classical
  have m := value_measurable hB
  refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero
    (X := fun i (x : W i) σ => B σ x - B σ (c i)) ?_ (fun i x => by fun_prop) fun i j hij x y => ?_
  · exact (motion_gaussian hB).of_isGaussianProcess fun p => ⟨{(p.2 : ℝ), c p.1},
      coord _ (p.2 : ℝ) (by simp) - coord _ (c p.1) (by simp), fun σ => rfl⟩
  · rw [increment_cov hB]
    rcases sep i j hij with h | h
    · have h1 := h x x.2 y y.2
      have h2 := h x x.2 _ (hc j)
      have h3 := h _ (hc i) y y.2
      have h4 := h _ (hc i) _ (hc j)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      ring
    · have h1 := h x x.2 y y.2
      have h2 := h x x.2 _ (hc j)
      have h3 := h _ (hc i) y y.2
      have h4 := h _ (hc i) _ (hc j)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      ring

/-- **The shift of the path.** Y is a linear combination of increments; under the density
exp(Y - Var Y / 2) the path has the law of B plus the covariance with Y. -/
theorem path_shift (hB : TwoSidedMotion Q B) {n : ℕ} (w a b : Fin n → ℝ) :
    let Y : S → ℝ := fun σ => ∑ i, w i * (B σ (b i) - B σ (a i))
    (Q.withDensity fun σ => ENNReal.ofReal (Real.exp (Y σ - variance Y Q / 2))).map B =
      Q.map fun σ x => B σ x + ∑ i, w i * (|x - a i| + |b i| - |x - b i| - |a i|) := by
  classical
  intro Y
  have m := value_measurable hB
  have mY : Measurable Y := by fun_prop
  have c (x : ℝ) : cov[fun σ => B σ x, Y; Q] =
      ∑ i, w i * (|x - a i| + |b i| - |x - b i| - |a i|) := by
    have l (i : Fin n) : MemLp (fun σ => w i * (B σ (b i) - B σ (a i))) 2 Q :=
      ((value_memLp hB (b i)).sub (value_memLp hB (a i))).const_mul (w i)
    have e : Y = ∑ i, fun σ => w i * (B σ (b i) - B σ (a i)) := by ext σ; simp [Y]
    rw [e, covariance_sum_right l (value_memLp hB x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [covariance_const_mul_right]
    congr 1
    have := increment_cov hB 0 x (a i) (b i)
    simp only [hB.pinned, sub_zero, zero_sub, abs_neg] at this
    rw [this]
  have mean : ∫ σ, Y σ ∂Q = 0 := by
    have i (x : ℝ) : Integrable (fun σ => B σ x) Q := (value_memLp hB x).integrable one_le_two
    change ∫ σ, ∑ i, w i * (B σ (b i) - B σ (a i)) ∂Q = 0
    rw [integral_finsetSum (f := fun j σ => w j * (B σ (b j) - B σ (a j))) _
      fun j _ => ((i _).sub (i _)).const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, integral_sub (i _) (i _), value_mean hB, value_mean hB]
    simp
  have G : IsGaussianProcess (Sum.elim (fun x σ => B σ x) fun _ : Unit => Y) Q := by
    refine (motion_gaussian hB).of_isGaussianProcess fun s => ?_
    rcases s with x | u
    · exact ⟨{x}, coord _ x (by simp), fun σ => rfl⟩
    · let I : Finset ℝ := Finset.univ.image a ∪ Finset.univ.image b
      have ha (i : Fin n) : a i ∈ I := by simp [I]
      have hb (i : Fin n) : b i ∈ I := by simp [I]
      exact ⟨I, ∑ i, w i • (coord I (b i) (hb i) - coord I (a i) (ha i)), fun σ => by
        simp [Y]⟩
  have := shift_law m mY G mean
  simp only [c] at this
  exact this

end TetrominoDeposition.Goe.Jump

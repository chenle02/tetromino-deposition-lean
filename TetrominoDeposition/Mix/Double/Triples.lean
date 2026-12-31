/-
Le Chen. L:mix-double: the three-offer means of the two restricted
triples differ by at most a power of the age, so their cubic covariances are close. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Double.Gains
public import TetrominoDeposition.Mix.Double.Cubic

@[expose] public section
noncomputable section

universe v

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.Double

open Graphical (Profile good)
open Endgame.Three (Point offer offer_int)
open Endgame.Offers (AtWindow)

section Units

variable {Ω : Type*} [MeasurableSpace Ω] {g x y : Ω → ℝ}

def scaled (g x y : Ω → ℝ) (B : ℝ) (w : Ω) : Point := ![g w / B, x w / B, y w / B]

lemma scaled_meas (hg : Measurable g) (hx : Measurable x) (hy : Measurable y) (B : ℝ) :
    Measurable (scaled g x y B) := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact hg.div_const B
  · exact hx.div_const B
  · exact hy.div_const B

/-- One scale factor from the gain, two from the squared difference. -/
lemma scaled_cov (ν : Measure Ω) {B : ℝ} (hB : 0 < B) (hg : Measurable g) (hx : Measurable x)
    (hy : Measurable y) : B ^ 3 * Endgame.Three.cov (ν.map (scaled g x y B)) =
      covariance g (fun w => (x w - y w) ^ 2) ν := by
  have h₀ : Measurable (fun u : Point => u 0) := measurable_pi_apply 0
  have h₁ : Measurable (fun u : Point => (u 1 - u 2) ^ 2) :=
    ((measurable_pi_apply 1).sub (measurable_pi_apply 2)).pow_const (2 : ℕ)
  rw [Endgame.Three.cov, covariance_map_fun h₀.aestronglyMeasurable h₁.aestronglyMeasurable
    (scaled_meas hg hx hy B).aemeasurable]
  change B ^ 3 * covariance (fun w => g w / B) (fun w => (x w / B - y w / B) ^ 2) ν = _
  simp_rw [← sub_div, div_pow]
  rw [covariance_fun_div_left, covariance_fun_div_right]
  field_simp

end Units

variable {ι : Type*} {l : Filter ι} {T : ι → ℕ} {b : ι → ℝ} {ε : ℝ} {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} {g x y : ∀ i, Ω i → ℝ}

/-- Growth of the order of the scale gives the moments of the normalized triple. -/
lemma scaled_moments (hb : Between l T b) (mg : ∀ i, Measurable (g i))
    (mx : ∀ i, Measurable (x i)) (my : ∀ i, Measurable (y i)) (hg : Growth l μ (size T b ε) g)
    (hx : Growth l μ (size T b ε) x) (hy : Growth l μ (size T b ε) y) :
    Moments l T (fun i => (μ i).map (scaled (g i) (x i) (y i) (b i))) ε := by
  intro q hq
  have one {f : ∀ i, Ω i → ℝ} (hf : Growth l μ (size T b ε) f) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l,
      Integrable (fun w => |f i w / b i| ^ q) (μ i) ∧
        (∫ w, |f i w / b i| ^ q ∂μ i) ≤ C * (T i : ℝ) ^ ((q : ℝ) * (ε / 2)) := by
    obtain ⟨C, hC, h⟩ := hf.2 q hq
    refine ⟨C, hC, ?_⟩
    filter_upwards [h, hb] with i h hb
    have h0 : 0 < b i := one_pos.trans_le hb.1
    simp only [abs_div, abs_of_pos h0, div_pow]
    refine ⟨h.1.div_const _, ?_⟩
    rw [integral_div, div_le_iff₀ (pow_pos h0 q)]
    refine h.2.trans_eq ?_
    rw [size, mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm (ε / 2)]
    ring
  obtain ⟨A, hA, ha⟩ := one hg
  obtain ⟨B, hB, hb'⟩ := one hx
  obtain ⟨C, hC, hc⟩ := one hy
  refine ⟨A + B + C, by positivity, ?_⟩
  filter_upwards [ha, hb', hc] with i ha hb' hc j
  have hm := scaled_meas (mg i) (mx i) (my i) (b i)
  have hj : AEStronglyMeasurable (fun u : Point => |u j| ^ q)
      ((μ i).map (scaled (g i) (x i) (y i) (b i))) :=
    ((continuous_abs.measurable.comp (measurable_pi_apply j)).pow_const q).aestronglyMeasurable
  rw [integrable_map_measure hj hm.aemeasurable, integral_map hm.aemeasurable hj]
  have hp : 0 ≤ (T i : ℝ) ^ ((q : ℝ) * (ε / 2)) := by positivity
  fin_cases j
  · exact ⟨ha.1, ha.2.trans (mul_le_mul_of_nonneg_right (by linarith) hp)⟩
  · exact ⟨hb'.1, hb'.2.trans (mul_le_mul_of_nonneg_right (by linarith) hp)⟩
  · exact ⟨hc.1, hc.2.trans (mul_le_mul_of_nonneg_right (by linarith) hp)⟩

variable {lo hi : ℝ≥0} {γ e K : ℝ} {N : ℕ}

/-- The normalized triple of the second interval. -/
def lateTriple (ε : ℝ) (i : Case.{v} lo hi γ e K N) (z : Profile ℝ × i.S) : Point :=
  triple i.X i.n i.A (rad ε i) (mid i.X i.n z, record (later i.X i.n) z.2)

/-- The normalized triple of the first interval. -/
def freshTriple (ε : ℝ) (i : Case.{v} lo hi γ e K N) (z : Profile ℝ × i.S) : Point :=
  triple i.X i.n i.A (rad ε i) (z.1, record i.X z.2)

lemma lateTriple_meas (ε : ℝ) (i : Case.{v} lo hi γ e K N) : Measurable (lateTriple ε i) :=
  (triple_meas i.X i.n i.A (rad ε i)).comp
    ((mid_meas i.X i.n).prodMk ((record_meas (later i.X i.n)).comp measurable_snd))

lemma freshTriple_meas (ε : ℝ) (i : Case.{v} lo hi γ e K N) : Measurable (freshTriple ε i) :=
  (triple_meas i.X i.n i.A (rad ε i)).comp
    (measurable_fst.prodMk ((record_meas i.X).comp measurable_snd))

/-- The second triple has the law of the first with the middle profile as the input. -/
lemma late_law (ε : ℝ) (i : Case.{v} lo hi γ e K N) : i.μ.map (lateTriple ε i) =
    ((i.μ.map (mid i.X i.n)).prod i.X.law).map (freshTriple ε i) := by
  have ht := triple_meas i.X i.n i.A (rad ε i)
  have h₁ : Measurable fun z : Profile ℝ × i.S => (mid i.X i.n z, record (later i.X i.n) z.2) :=
    (mid_meas i.X i.n).prodMk ((record_meas (later i.X i.n)).comp measurable_snd)
  have h₂ : Measurable fun z : Profile ℝ × i.S => (z.1, record i.X z.2) :=
    measurable_fst.prodMk ((record_meas i.X).comp measurable_snd)
  have : IsProbabilityMeasure (i.μ.map (mid i.X i.n)) :=
    (Measure.isProbabilityMeasure_map_iff (mid_meas i.X i.n).aemeasurable).2 inferInstance
  have e₁ : i.μ.map (lateTriple ε i) =
      (i.μ.map fun z => (mid i.X i.n z, record (later i.X i.n) z.2)).map
        (triple i.X i.n i.A (rad ε i)) := (Measure.map_map ht h₁).symm
  have e₂ : ((i.μ.map (mid i.X i.n)).prod i.X.law).map (freshTriple ε i) =
      (((i.μ.map (mid i.X i.n)).prod i.X.law).map fun z => (z.1, record i.X z.2)).map
        (triple i.X i.n i.A (rad ε i)) := (Measure.map_map ht h₂).symm
  have hp := (MeasurePreserving.id (i.μ.map (mid i.X i.n))).prod
    (⟨record_meas i.X, rfl⟩ : MeasurePreserving (record i.X) i.X.law (i.X.law.map (record i.X)))
  rw [e₁, e₂, mid_law]
  exact congrArg _ hp.map_eq.symm

section Bounds

variable {U O : ℕ → ℝ} (hR : UniformRestriction.{v})
  (hξ : ∀ i : Case.{v} lo hi γ e K N, RoughBy U i.ξ)
  (hν : ∀ i : Case.{v} lo hi γ e K N, RoughBy O i.ν)
  (hI : ∀ i : Case.{v} lo hi γ e K N, i.X.Invariant i.ν)

omit [∀ i, MeasurableSpace (Ω i)] in
lemma triple_scaled (ε : ℝ) (i : Case.{v} lo hi γ e K N) :
    lateTriple ε i = scaled (lateGain ε i) (fun z => mid i.X i.n z (rad ε i))
        (fun z => mid i.X i.n z (-(rad ε i : ℤ))) i.A ∧
      freshTriple ε i = scaled (freshGain ε i) (fun z => z.1 (rad ε i))
        (fun z => z.1 (-(rad ε i : ℤ))) i.A := ⟨rfl, rfl⟩

include hR hξ

lemma mid_growth (he : 0 < ε) (y : Case.{v} lo hi γ e K N → ℤ) (hy : ∀ i, |y i| ≤ rad ε i) :
    Growth (far.{v} lo hi γ e K N) Case.μ (size Case.n Case.A ε) (fun i z => mid i.X i.n z (y i)) :=
  (((one_age hR hξ he y).add (site_growth hξ he y hy)).sub
    ((one_age hR hξ he fun _ => 0).add (site_growth hξ he (fun _ => 0) fun i => by simp))).congr
    fun i => Eventually.of_forall fun z => by
      simp only [mid, Ages.Diagram.current]
      ring

lemma triple_moments (he : 0 < ε) :
    Moments (far.{v} lo hi γ e K N) Case.n (fun i => i.μ.map (lateTriple ε i)) ε ∧
      Moments (far.{v} lo hi γ e K N) Case.n (fun i => i.μ.map (freshTriple ε i)) ε :=
  ⟨scaled_moments between (lateGain_meas ε) (fun i => (mid_meas i.X i.n).eval)
      (fun i => (mid_meas i.X i.n).eval) (late_growth hR hξ he)
      (mid_growth hR hξ he (fun i => rad ε i) fun i => by simp)
      (mid_growth hR hξ he (fun i => -(rad ε i : ℤ)) fun i => by simp),
    scaled_moments between (freshGain_meas ε) (fun i => measurable_fst.eval)
      (fun i => measurable_fst.eval) (fresh_growth hR hξ he)
      (site_growth hξ he (fun i => rad ε i) fun i => by simp)
      (site_growth hξ he (fun i => -(rad ε i : ℤ)) fun i => by simp)⟩

include hν hI

/-- E:mix-35 for the walk and for the middle profile, on one window for each case. -/
lemma windows (he : 0 < ε) (hεγ : ε < γ) (h0 : 0 < e) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in far.{v} lo hi γ e K N,
      AtWindow (Gaussian.radius (rad ε i)) (i.μ.map (mid i.X i.n)) i.ξ
        (C * i.A * (i.n : ℝ) ^ (-e)) := by
  let H := ε + 1 + e
  have hH : 0 < H := by positivity
  obtain ⟨C₁, hC₁, h₁⟩ := losses (ρ := rad ε) hR hν he (wide_rad he) .start le_rfl hH
  obtain ⟨C₂, hC₂, h₂⟩ := losses (ρ := rad ε) hR hξ he (wide_rad he) .start le_rfl hH
  obtain ⟨M, J, E, hg⟩ := hR U
  refine ⟨3 * K + 20 * (C₁ + C₂), by positivity, ?_⟩
  filter_upwards [h₁, h₂, far_ge (max N 1), far_power 4 (sub_pos.2 hεγ), far_power 1 he]
    with i h₁ h₂ hi hp hp₁
  have hn : 1 ≤ i.n := (le_max_right _ _).trans hi
  have ht : (1 : ℝ) ≤ i.n := by exact_mod_cast hn
  have ht0 : (0 : ℝ) < i.n := by linarith
  have hA := i.scale.1
  have hA2 : 1 ≤ i.A ^ 2 := one_le_pow₀ hA
  have hs : (0 : ℝ) ≤ i.n ∧ (i.n : ℝ) ≤ 2 * i.n := ⟨ht0.le, by linarith⟩
  have hx : 1 ≤ (i.n : ℝ) ^ ε * i.A ^ 2 := one_le_mul_of_one_le_of_one_le hp₁ hA2
  have hr : (rad ε i : ℝ) ≤ (i.n : ℝ) ^ ε * i.A ^ 2 + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  -- The window of radius 2r is inside the window of the hypothesis.
  have hw : AtWindow (Gaussian.radius (rad ε i + rad ε i)) i.ν i.ξ
      (K * i.A * (i.n : ℝ) ^ (-e)) := by
    intro I hI' hsub f
    refine i.close i.n i.A ((le_max_left _ _).trans hi) i.scale I hI' (fun j hj => ?_) f
    have hj' : |j| ≤ ((rad ε i + rad ε i : ℕ) : ℤ) := abs_le.2 (Finset.mem_Icc.1 (hsub hj))
    have hj₁ : |(j : ℝ)| ≤ rad ε i + rad ε i := by exact_mod_cast hj'
    have hγ : 4 * ((i.n : ℝ) ^ ε * i.A ^ 2) ≤ (i.n : ℝ) ^ γ * i.A ^ 2 := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc 4 * (i.n : ℝ) ^ ε ≤ (i.n : ℝ) ^ (γ - ε) * (i.n : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right hp (by positivity)
        _ = (i.n : ℝ) ^ γ := by rw [← Real.rpow_add ht0, sub_add_cancel]
    linarith
  let κ := (C₁ + C₂) * (i.n : ℝ) ^ (-H)
  have hκ : 0 ≤ (i.n : ℝ) ^ (-H) := by positivity
  have int {σ : Gaussian.Law} [IsProbabilityMeasure σ] (j : ℤ)
      (h : Integrable (fun z => |restrictLoss i.X .start i.n j (rad ε i) z| ^ 1)
        (σ.prod i.X.law)) :
      Integrable (restrictLoss i.X .start i.n j (rad ε i)) (σ.prod i.X.law) := by
    simp only [pow_one] at h
    exact (integrable_norm_iff (Restrict.loss_ae i.X σ .start _ _
      (Nat.cast_nonneg _)).aestronglyMeasurable).1 h
  have l₁ : Local i.X i.n (rad ε i) κ i.ν := by
    refine ⟨fun j => ((hI i).1 j).1, fun j => (((hI i).2 _ hs.1).2 j).1,
      fun j => int j (h₁ _ hs.1 hs.2 j).1, fun j => ?_⟩
    have h := (h₁ _ hs.1 hs.2 j).2
    simp only [pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hκ)
  have l₂ : Local i.X i.n (rad ε i) κ i.ξ := by
    refine ⟨fun j => ?_, fun j => ?_, fun j => int j (h₂ _ hs.1 hs.2 j).1, fun j => ?_⟩
    · have h := (site_moment i.walk.1 (hξ i) (m := j.natAbs + 1) (by omega) le_rfl
        (x := j) (by rw [Int.abs_eq_natAbs]; omega)).1
      simp only [pow_one] at h
      exact (integrable_norm_iff (measurable_pi_apply j).aestronglyMeasurable).1 h
    · have h := (moment_nat (q := 1) (by
        simpa only [Nat.cast_one] using (hg i.S i.X i.n i.A ht i.scale i.ξ (hξ i) i.n hs.1 hs.2 j 1
          le_rfl).1) (zero_le_one.trans hA)).1
      simp only [pow_one] at h
      exact (integrable_norm_iff (Restrict.current_meas i.X _ _).aestronglyMeasurable).1 h
    · have h := (h₂ _ hs.1 hs.2 j).2
      simp only [pow_one] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hκ)
  have hm := middle_close (m := rad ε i) ((hI i).2 _ hs.1).1 hw l₁ l₂
  -- The losses at all sites of the window are below the same power.
  have hsum : (2 * (rad ε i : ℝ) + 1) * κ ≤ 5 * (C₁ + C₂) * (i.A * (i.n : ℝ) ^ (-e)) := by
    have h₃ : 2 * (rad ε i : ℝ) + 1 ≤ 5 * ((i.n : ℝ) ^ ε * i.n) := by
      have := mul_le_mul_of_nonneg_left (Restrict.scale_square ht0.le i.scale)
        (Real.rpow_nonneg ht0.le ε)
      linarith
    have h₄ : (i.n : ℝ) ^ ε * i.n * (i.n : ℝ) ^ (-H) = (i.n : ℝ) ^ (-e) := by
      nth_rw 2 [← Real.rpow_one (i.n : ℝ)]
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
      congr 1
      dsimp [H]
      ring
    have h₅ : (i.n : ℝ) ^ (-e) ≤ i.A * (i.n : ℝ) ^ (-e) :=
      le_mul_of_one_le_left (by positivity) hA
    calc _ ≤ 5 * ((i.n : ℝ) ^ ε * i.n) * κ := mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ = 5 * (C₁ + C₂) * ((i.n : ℝ) ^ ε * i.n * (i.n : ℝ) ^ (-H)) := by dsimp [κ]; ring
      _ ≤ _ := by rw [h₄]; exact mul_le_mul_of_nonneg_left h₅ (by positivity)
  intro I hI' hsub f
  obtain ⟨a, b, c⟩ := hm I hI' hsub f
  refine ⟨a, b, c.trans ?_⟩
  linarith

/-- The cubic covariances of the two triples. -/
theorem triples_compared (he : 0 < ε) (hεγ : ε < γ) (h0 : 0 < e) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in far.{v} lo hi γ e K N,
      |covariance (lateGain ε i) (fun z => lateStep ε i z ^ 2) i.μ -
        covariance (freshGain ε i) (fun z => freshStep ε i z ^ 2) i.μ| ≤
          C * (i.n : ℝ) ^ (5 * ε - e) * i.A ^ 3 := by
  obtain ⟨m₁, m₂⟩ := triple_moments hR hξ he
  obtain ⟨C, hC, hw⟩ := windows hR hξ hν hI he hεγ h0 hK
  have p₁ (i : Case.{v} lo hi γ e K N) : IsProbabilityMeasure (i.μ.map (lateTriple ε i)) :=
    (Measure.isProbabilityMeasure_map_iff (lateTriple_meas ε i).aemeasurable).2 inferInstance
  have p₂ (i : Case.{v} lo hi γ e K N) : IsProbabilityMeasure (i.μ.map (freshTriple ε i)) :=
    (Measure.isProbabilityMeasure_map_iff (freshTriple_meas ε i).aemeasurable).2 inferInstance
  have ho {P : Case.{v} lo hi γ e K N → Measure Point} [∀ i, IsProbabilityMeasure (P i)]
      (h : Moments (far.{v} lo hi γ e K N) Case.n P ε) :
      ∀ᶠ i in far.{v} lo hi γ e K N, ∀ z, Integrable (offer z) (P i) := by
    obtain ⟨_, _, h⟩ := h 1 le_rfl
    filter_upwards [h] with i h
    refine offer_int fun j => ?_
    have := (h j).1
    simp only [pow_one] at this
    exact (integrable_norm_iff (measurable_pi_apply j).aestronglyMeasurable).1 this
  have hoffer : ∀ᶠ i in far.{v} lo hi γ e K N, ∀ z : Point,
      |(∫ x, offer z x ∂i.μ.map (lateTriple ε i)) -
        ∫ x, offer z x ∂i.μ.map (freshTriple ε i)| ≤ C * (i.n : ℝ) ^ (-e) := by
    filter_upwards [hw, ho m₁, ho m₂] with i hw h₁ h₂ z
    have hA : 0 < i.A := one_pos.trans_le i.scale.1
    have : IsProbabilityMeasure (i.μ.map (mid i.X i.n)) :=
      (Measure.isProbabilityMeasure_map_iff (mid_meas i.X i.n).aemeasurable).2 inferInstance
    have hm := (freshTriple_meas ε i).aemeasurable (μ := (i.μ.map (mid i.X i.n)).prod i.X.law)
    have hm' := (freshTriple_meas ε i).aemeasurable (μ := i.μ)
    specialize h₁ z
    specialize h₂ z
    rw [late_law] at h₁ ⊢
    have a₁ := h₁.aestronglyMeasurable
    have a₂ := h₂.aestronglyMeasurable
    rw [integrable_map_measure a₁ hm] at h₁
    rw [integrable_map_measure a₂ hm'] at h₂
    rw [integral_map hm a₁, integral_map hm' a₂]
    have hpin : Endgame.Offers.Pinned (i.μ.map (mid i.X i.n)) := by
      refine (ae_map_iff (mid_meas i.X i.n).aemeasurable
        (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).2 ?_
      exact Eventually.of_forall fun z => sub_self _
    refine (three_close hA hw hpin i.walk.1 z h₁ h₂).trans_eq ?_
    field_simp
  obtain ⟨B, hB, h⟩ := cubic_compared (P := fun i => i.μ.map (lateTriple ε i))
    (Q := fun i => i.μ.map (freshTriple ε i)) (far_ge 1) he m₁ m₂ hC hoffer
  refine ⟨B, hB, h.mono fun i hi => ?_⟩
  have hA : 0 < i.A := one_pos.trans_le i.scale.1
  have e₁ := scaled_cov i.μ hA (lateGain_meas ε i) ((mid_meas i.X i.n).eval (a := (rad ε i : ℤ)))
    ((mid_meas i.X i.n).eval (a := -(rad ε i : ℤ)))
  have e₂ := scaled_cov i.μ hA (freshGain_meas ε i)
    ((measurable_pi_apply (rad ε i : ℤ)).comp measurable_fst)
    ((measurable_pi_apply (-(rad ε i : ℤ))).comp measurable_fst)
  change i.A ^ 3 * Endgame.Three.cov (i.μ.map (lateTriple ε i)) =
    covariance (lateGain ε i) (fun z => lateStep ε i z ^ 2) i.μ at e₁
  change i.A ^ 3 * Endgame.Three.cov (i.μ.map (freshTriple ε i)) =
    covariance (freshGain ε i) (fun z => freshStep ε i z ^ 2) i.μ at e₂
  rw [← e₁, ← e₂, ← mul_sub, abs_mul, abs_of_pos (pow_pos hA 3), mul_comm]
  exact mul_le_mul_of_nonneg_right hi (pow_pos hA 3).le

end Bounds

end TetrominoDeposition.Mix.Double

/-
Le Chen. T:sh-order. Derivatives of the mean in the slope, and the covariance
with the square increment over a growing radius. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Response.Age

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh

open Graphical Cell Endgame Endgame.Curvature

universe u

namespace Response

variable {ρ v z p : ℝ} {n : Counts} {s : Time} {X U V : Profile ℝ} {t k : ℕ}
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0} {K : Ω → ℕ}
  {g : Ω × Profile ℝ → ℝ}

/-- The input with the slope p added. -/
def tilted (p : ℝ) (X : Profile ℝ) : Profile ℝ := fun i => X i + p * (i : ℝ)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
lemma tilt_ae (hw : Gaussian.Walk ν d) (hg : Reads ρ v N s g) (hn : ∀ᵐ ω ∂P, good (N ω))
    (p : ℝ) : ∀ᵐ w ∂P.prod ν, tiltValue ρ v N s p w.swap = g (w.1, tilted p w.2) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn,
    Measure.quasiMeasurePreserving_snd.ae hw.1] with w h h0
  rw [hg.eq _ _ h]
  change centred ρ v (N w.1) full 0 s (tilted p w.2) 0 = _ - tilted p w.2 0
  rw [show tilted p w.2 0 = 0 by simp [tilted, h0], sub_zero]

lemma tilt_bound (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (hk : Held ρ n s k) (p : ℝ)
    (X : Profile ℝ) :
    |slabGain ρ v n full s 0 (tilted p X)| ≤ |slabGain ρ v n full s 0 X| + |p| * k := by
  have hb (x : ℤ) (a : ℝ) (h : best ρ n full 0 s x 0 = ↑a) : |p * (x : ℝ)| ≤ |p| * k := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk x a h) (abs_nonneg _)
  have h₁ := run_compare (U := tilted p X) (V := X) (z := |p| * k) hρ hn fun x a h =>
    add_le_add le_rfl (abs_le.mp (hb x a h)).2
  have h₂ := run_compare (U := X) (V := tilted p X) (z := |p| * k) hρ hn fun x a h => by
    unfold tilted; linarith only [(abs_le.mp (hb x a h)).1]
  have h0 : tilted p X 0 = X 0 := by simp [tilted]
  have hd : |slabGain ρ v n full s 0 (tilted p X) - slabGain ρ v n full s 0 X| ≤ |p| * k := by
    rw [Gains.gain_eq, Gains.gain_eq, h0, abs_le]
    constructor <;> linarith only [h₁, h₂]
  linarith only [hd, abs_sub_abs_le_abs_sub (slabGain ρ v n full s 0 (tilted p X))
    (slabGain ρ v n full s 0 X)]

lemma tilted_meas (p : ℝ) : Measurable (tilted p) := by unfold tilted; fun_prop

omit [IsProbabilityMeasure P] in
lemma radius_L1 {t : ℕ} (h : Covers P (bare N) t K) : Integrable (fun ω => (K ω : ℝ)) P := by
  have hm : Measurable fun ω => (K ω : ℝ) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp h.meas
  refine (h.exp 1).mono' hm.aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), one_mul]
  linarith only [Real.add_one_le_exp (K ω : ℝ)]

lemma tilt_int (hρ : ρ ∈ Icc (0 : ℝ) 1) (hg : Reads ρ v N s g) {t : ℕ}
    (h : Covers P (bare N) t K) (hk : ∀ᵐ ω ∂P, good (N ω) ∧ Held ρ (N ω) s (K ω))
    (hf : MemLp g 2 (P.prod ν)) (p : ℝ) :
    Integrable (fun w : Ω × Profile ℝ => g (w.1, tilted p w.2)) (P.prod ν) := by
  have hm : Measurable (fun w : Ω × Profile ℝ => g (w.1, tilted p w.2)) :=
    hg.meas.comp (measurable_fst.prodMk ((tilted_meas p).comp measurable_snd))
  refine ((hf.integrable one_le_two).abs.add
    (((radius_L1 h).comp_fst ν).const_mul |p|)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hk] with w hw
  have := tilt_bound (v := v) hρ hw.1 hw.2 p w.2
  rw [Real.norm_eq_abs, hg.eq _ _ hw.1]
  simpa only [Pi.add_apply, ← hg.eq _ _ hw.1] using this

omit [IsProbabilityMeasure P] in
lemma envelope {t : ℕ} (h : Covers P (bare N) t K) (hw : Gaussian.Walk ν d) (hd : 0 < d)
    (hg : Measurable g) (hf : MemLp g 2 (P.prod ν)) :
    Dominated (P.prod ν) g (linear K d) (quadratic K d) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hm : Measurable (linear K d) := (across_meas h.meas).div_const _
  have hn : Measurable (quadratic (Ω := Ω) K d) :=
    (measurable_const.mul ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (h.meas.comp measurable_fst))).div_const _
  refine ⟨hg, hm, hn, ?_⟩
  let E := fun w => Real.exp (3 * (|linear K d w| + |quadratic K d w|))
  have he : MemLp E 2 (P.prod ν) := by
    have m : Measurable E := (measurable_const.mul (hm.norm.add hn.norm)).exp
    apply (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr
    refine (h.exp_abs hw (12 / d) (6 / d)).congr ?_
    filter_upwards with w
    dsimp [E, linear, quadratic]
    rw [sq, ← Real.exp_add, abs_div, abs_of_pos hd', abs_of_nonneg
      (by positivity : 0 ≤ 2 * (K w.1 : ℝ) / d)]
    congr 1
    ring
  exact hf.norm.integrable_mul (he.const_mul 2)

lemma shifted_gain (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (hk : Held ρ n s k) (p : ℝ)
    (X : Profile ℝ) :
    slabGain ρ v n full s 0 (tilted p X) = slabGain ρ v n full s 0 (shifted k p X) := by
  have e (x : ℤ) (hx : |x| ≤ (k : ℤ)) : tilted p X x = shifted k p X x := by
    change X x + p * (x : ℝ) = X x + p * overlap (-k) k x
    rw [overlap_symm hx]
  rw [Gains.gain_eq, Gains.gain_eq, run_agree hρ hn hk e, e 0 (by simp)]

lemma translated (hρ : ρ ∈ Icc (0 : ℝ) 1) (hw : Gaussian.Walk ν d) (hd : 0 < d)
    (hg : Reads ρ v N s g) {t : ℕ} (h : Covers P (bare N) t K)
    (hk : ∀ᵐ ω ∂P, good (N ω) ∧ Held ρ (N ω) s (K ω)) (hf : MemLp g 2 (P.prod ν))
    (hp : |p| ≤ 1) :
    slopeMean ρ v ν P N s p = transform (P.prod ν) g (linear K d) (quadratic K d) p := by
  have ht := tilt_int hρ hg h hk hf p
  have hi := (envelope h hw hd hg.meas hf).integrable hp
  unfold slopeMean transform
  rw [← integral_prod_swap, integral_congr_ae (tilt_ae hw hg (hk.mono fun _ h => h.1) p),
    integral_prod _ ht, integral_prod _ hi]
  refine integral_congr_ae ?_
  filter_upwards [hk, h.covers, ht.prod_right_ae, hi.prod_right_ae] with ω hω hc h₁ h₂
  have hs : (fun X => g (ω, tilted p X)) = fun X => g (ω, shifted (K ω) p X) := by
    funext X
    rw [hg.eq _ _ hω.1, hg.eq _ _ hω.1, shifted_gain hρ hω.1 hω.2]
  simp only [hs] at h₁ ⊢
  exact walk_shift hd hw hc.2.1 (hg.meas.comp measurable_prodMk_left) p h₁ h₂

lemma mean_deriv (hρ : ρ ∈ Icc (0 : ℝ) 1) (hw : Gaussian.Walk ν d) (hd : 0 < d)
    (hg : Reads ρ v N s g) {t : ℕ} (h : Covers P (bare N) t K)
    (hk : ∀ᵐ ω ∂P, good (N ω) ∧ Held ρ (N ω) s (K ω)) (hf : MemLp g 2 (P.prod ν)) :
    ((∀ᶠ p : ℝ in 𝓝 0, Integrable (tiltValue ρ v N s p) (ν.prod P) ∧
        DifferentiableAt ℝ (slopeMean ρ v ν P N s) p) ∧
      HasDerivAt (deriv (slopeMean ρ v ν P N s)) (slabResponse ρ v ν P N s) 0) ∧
    Integrable (fun w => g w * centered K d w) (P.prod ν) ∧
    (d : ℝ) ^ 2 * slabResponse ρ v ν P N s = ∫ w, g w * centered K d w ∂P.prod ν := by
  have he := envelope h hw hd hg.meas hf
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hsmall : ∀ᶠ p : ℝ in 𝓝 0, |p| < 1 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num)
  have hs : slopeMean ρ v ν P N s =ᶠ[𝓝 0]
      transform (P.prod ν) g (linear K d) (quadratic K d) :=
    hsmall.mono fun p hp => translated hρ hw hd hg h hk hf hp.le
  have h₂ := he.second.2.congr_of_eventuallyEq hs.deriv
  have hr : slabResponse ρ v ν P N s = _ := h₂.deriv
  refine ⟨⟨?_, by rw [hr]; exact h₂⟩, ?_, ?_⟩
  · filter_upwards [hsmall, hs.eventuallyEq_nhds] with p hp hp'
    refine ⟨?_, ((he.first hp).2.congr_of_eventuallyEq hp').differentiableAt⟩
    have hi := (tilt_int hρ hg h hk hf p).congr
      ((tilt_ae hw hg (hk.mono fun _ h => h.1) p).mono fun _ h => h.symm)
    exact hi.swap
  · refine (he.second.1.const_mul ((d : ℝ) ^ 2)).congr (.of_forall fun w => ?_)
    exact scaled_kernel hd' _ w
  · rw [hr, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun w => scaled_kernel hd' _ w)

/-- The covariance with the square increment over any growing deterministic radius. -/
lemma cov_limit (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hw : Gaussian.Walk ν d) (hd : 0 < d)
    (hg : Reads ρ v N s g) :
    Tendsto (fun r : ℕ => covariance g (squareInc r) (P.prod ν)) atTop
      (𝓝 ((d : ℝ) ^ 2 * slabResponse ρ v ν P N s)) := by
  obtain ⟨t, K, h, hk⟩ := radius hN hρ s
  have hf := gain_L2 (ν := ν) hN hρ hw hg
  have he := disappearing h hw hf
  have e (r : ℕ) : (∫ w, row ν d g (max (K w) r) w - row ν d g r w ∂P) =
      (d : ℝ) ^ 2 * slabResponse ρ v ν P N s - covariance g (squareInc r) (P.prod ν) := by
    obtain ⟨-, hi, hr⟩ := mean_deriv hρ hw hd hg (h.enlarge r) (hk r) hf
    have h₁ : Integrable (fun w => row ν d g (max (K w) r) w) P := hi.integral_prod_left
    have h₂ : Integrable (row ν d g r) P := (test_product hw hf r).integral_prod_left
    rw [integral_sub h₁ h₂, integral_row hw hf, hr, integral_prod _ hi]
    rfl
  simp_rw [e] at he
  have hs := (tendsto_const_nhds (x := (d : ℝ) ^ 2 * slabResponse ρ v ν P N s)).sub he
  simpa using hs

lemma differentiable (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hw : Gaussian.Walk ν d)
    (hd : 0 < d) (v : ℝ) (s : Time) :
    (∀ᶠ p : ℝ in 𝓝 0, Integrable (tiltValue ρ v N s p) (ν.prod P) ∧
        DifferentiableAt ℝ (slopeMean ρ v ν P N s) p) ∧
      HasDerivAt (deriv (slopeMean ρ v ν P N s)) (slabResponse ρ v ν P N s) 0 := by
  obtain ⟨g, hg⟩ := exists_reads hN hρ v s
  obtain ⟨t, K, h, hk⟩ := radius hN hρ s
  exact (mean_deriv hρ hw hd hg (h.enlarge 0) (hk 0) (gain_L2 hN hρ hw hg)).1

end Response
end TetrominoDeposition.Sh

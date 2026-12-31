/-
Le Chen. The equation of the phase and its solution: L = exp(i h p³/3) up to every power of t, for
|p| ≤ t^(-37), uniformly over the site. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Cells
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Jump

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma avg_snd (hB : TwoSidedMotion Q B) (k : Ω → ℝ → ℝ → ℝ) {f : (ℝ → ℝ) → ℂ}
    (mf : Measurable f) : avg P Q k B (fun q => f q.2) = ∫ σ, f (B σ) ∂Q := by
  have h := integral_map (μ := P.prod Q) (φ := Prod.snd) (f := fun σ => f (B σ))
    measurable_snd.aemeasurable (mf.comp hB.measurable).aestronglyMeasurable
  rw [Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h.symm

/-- The middle factor with the derivative of the second half of the first cell. -/
def midfac (t p a : ℝ) (q : Pt) : ℂ :=
  (Complex.I * (rgt t (a + t ^ 76) q : ℝ) + (2 * p * half t : ℝ)) *
    wave (t ^ 76) p (q.2 (a + 2 * t ^ 76 - half t) - q.2 (a + t ^ 76 - half t))

lemma midfac_meas (t p a : ℝ) : Measurable (midfac t p a) :=
  (((Complex.measurable_ofReal.comp (rgt_meas t _)).const_mul _).add_const _).mul
    ((wave_measurable _ _).comp ((value_meas _).sub (value_meas _)))

lemma midfac_local {t : ℝ} (ht : t ∈ Small) (p a : ℝ) :
    Local (a + t ^ 76 - half t) (a + 2 * t ^ 76 - half t) (midfac t p a) := by
  have h := half_pos ht
  have e := half_eq t
  exact (rgt_local ht (y := a + t ^ 76) (v := a + 2 * t ^ 76 - half t) (by linarith)).comp₂
    (increment_local (x := a + t ^ 76 - half t) (y := a + 2 * t ^ 76 - half t)
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩)
    fun x y => (Complex.I * (x : ℝ) + (2 * p * half t : ℝ)) * wave (t ^ 76) p y

lemma memLp_of_moment {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {A : ℝ}
    (h : eLpNorm f 2 μ ≤ ENNReal.ofReal A) : MemLp f 2 μ :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h.trans_lt ENNReal.ofReal_lt_top)

lemma value_L2 (hB : TwoSidedMotion Q B) (y : ℝ) :
    MemLp (fun p : Ω × S => B p.2 y) 2 (P.prod Q) :=
  (value_memLp hB y).comp_measurePreserving measurePreserving_snd

lemma lft_L2 (hB : TwoSidedMotion Q B) {A t : ℝ} (M : Moment P Q K B A t) (a : ℝ) :
    MemLp (fun p : Ω × S => lft t a (K (t ^ 120) p.1, B p.2)) 2 (P.prod Q) :=
  ((value_L2 hB _).sub (value_L2 hB _)).sub (memLp_of_moment (M.2 a))

lemma rgt_L2 (hB : TwoSidedMotion Q B) {A t : ℝ} (M : Moment P Q K B A t) (y : ℝ) :
    MemLp (fun p : Ω × S => rgt t y (K (t ^ 120) p.1, B p.2)) 2 (P.prod Q) :=
  ((value_L2 hB _).sub (value_L2 hB _)).add (memLp_of_moment (M.2 y))

lemma K_meas (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) {t : ℝ} (ht : t ∈ Small) :
    AEMeasurable (fun p : Ω × S => ((K (t ^ 120) p.1, B p.2) : Pt)) (P.prod Q) :=
  pt_meas hB (kernel_meas ev ht).aemeasurable

/-- The mean of the middle factor. -/
lemma midfac_mean (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) {A t p : ℝ}
    (ht : t ∈ Small) (M : Moment P Q K B A t) (hp : |p| ≤ t⁻¹ ^ 37) (a : ℝ) :
    avg P Q (K (t ^ 120)) B (midfac t p a) = Complex.I * middle P Q K B t p a := by
  have h := half_pos ht
  have e := half_eq t
  have mK := K_meas hB ev ht
  let g : Pt → ℂ := fun q => (Complex.I * (q.2 (a + t ^ 76) - q.2 (a + t ^ 76 - half t) : ℝ) +
    (2 * p * half t : ℝ)) *
      wave (t ^ 76) p (q.2 (a + 2 * t ^ 76 - half t) - q.2 (a + t ^ 76 - half t))
  have mw : Measurable fun q : Pt =>
      wave (t ^ 76) p (q.2 (a + 2 * t ^ 76 - half t) - q.2 (a + t ^ 76 - half t)) :=
    (wave_measurable _ _).comp ((value_meas _).sub (value_meas _))
  have g0 : avg P Q (K (t ^ 120)) B g = 0 := by
    have := avg_snd (P := P) hB (K (t ^ 120)) (f := fun H => g (fun _ _ => 0, H)) (by
      have : Measurable g := (((Complex.measurable_ofReal.comp
        ((value_meas _).sub (value_meas _))).const_mul _).add_const _).mul mw
      exact this.comp (measurable_const.prodMk measurable_id))
    refine this.trans ?_
    have hm := half_mean hB (x := a + t ^ 76 - half t) (y := a + t ^ 76)
      (z := a + 2 * t ^ 76 - half t) (by linarith) (by linarith) p
    rw [show a + t ^ 76 - (a + t ^ 76 - half t) = half t by ring,
      show a + 2 * t ^ 76 - half t - (a + t ^ 76 - half t) = t ^ 76 by ring] at hm
    exact hm
  have v1 : t ^ 76 ≤ 2 * t ^ 76 := by linarith
  have i1 : Integrable (fun p' : Ω × S => g (K (t ^ 120) p'.1, B p'.2)) (P.prod Q) := by
    have l := (((value_L2 (P := P) hB (a + t ^ 76)).sub (value_L2 hB (a + t ^ 76 - half t))
      ).integrable one_le_two).abs
    refine ((l.add (integrable_const 2)).const_mul 3).mono' ?_
      (.of_forall fun p' => factor_bound ht hp h.le (by linarith) v1 _ _)
    exact ((((Complex.measurable_ofReal.comp ((value_meas _).sub (value_meas _))).const_mul
      _).add_const _).mul mw |>.comp_aemeasurable mK).aestronglyMeasurable
  have i2 : Integrable (fun p' : Ω × S => Complex.I *
      ((wcur t (a + t ^ 76) (K (t ^ 120) p'.1, B p'.2) : ℂ) * wave (t ^ 76) p
        (B p'.2 (a + 2 * t ^ 76 - half t) - B p'.2 (a + t ^ 76 - half t)))) (P.prod Q) := by
    have l := ((memLp_of_moment (M.2 (a + t ^ 76))).integrable one_le_two).abs
    refine Integrable.const_mul ((l.const_mul 3).mono' ?_ (.of_forall fun p' => ?_)) _
    · exact (((Complex.measurable_ofReal.comp (wcur_meas t _)).mul mw).comp_aemeasurable
        mK).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (wave_bound ht hp v1 _) (abs_nonneg _)
  have split : avg P Q (K (t ^ 120)) B (midfac t p a) = avg P Q (K (t ^ 120)) B g +
      Complex.I * middle P Q K B t p a := by
    unfold avg middle avg
    rw [← integral_const_mul, ← integral_add i1 i2]
    refine integral_congr_ae (.of_forall fun p' => ?_)
    simp only [midfac, g, rgt]
    push_cast
    ring
  rw [split, g0, zero_add]

/-- The two identities. -/
theorem phase_identities (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) :
    ∃ (A : ℝ) (ρ : ℝ → ℝ), 0 < A ∧ Negl Small id ρ ∧ (∀ t ∈ Small, Moment P Q K B A t) ∧
      ∀ t p a : ℝ, t ∈ Small → |p| ≤ t⁻¹ ^ 37 →
        ‖1 - phase P Q K B t p a * right P Q K B t p (a + 2 * t ^ 76)‖ ≤ ρ t ∧
        ‖dphase P Q K B t p a * right P Q K B t p (a + 2 * t ^ 76) + phase P Q K B t p a *
          (Complex.I * middle P Q K B t p a) * right P Q K B t p (a + 2 * t ^ 76)‖ ≤ ρ t := by
  obtain ⟨A, C, c, hA, hC, hc, M, H⟩ := cells hB ev
  have un : Unit01 Small (id : ℝ → ℝ) := fun t ht => ⟨ht.1, small_le ht⟩
  refine ⟨A, fun t => 2 * (3 * (4 * A + 2)) * √(bad C c 1 t), hA,
    Negl.poly_mul un (poly_const _) ((bad_negl un (poly_const 1) hc).sqrt un), M,
    fun t p a ht hp => ?_⟩
  obtain ⟨T, mT, U, pU, copy, cc, law, ind, ψH⟩ := H t a ht
  have h := half_pos ht
  have e := half_eq t
  have ck := kernel_cont ev ht
  set w₁ : Pt → ℂ := fun q => wave (t ^ 76 - half t) p (lft t a q)
  set d₁ : Pt → ℂ := fun q => dwave (t ^ 76 - half t) p (lft t a q)
  set w₂ : Pt → ℂ := fun q =>
    wave (t ^ 76) p (q.2 (a + 2 * t ^ 76 - half t) - q.2 (a + t ^ 76 - half t))
  set w₃ : Pt → ℂ := fun q => wave (half t) p (rgt t (a + 2 * t ^ 76) q)
  have m₁ : Measurable w₁ := (wave_measurable _ _).comp (lft_meas t a)
  have n₁ : Measurable d₁ := (dwave_measurable _ _).comp (lft_meas t a)
  have m₂ : Measurable w₂ := (wave_measurable _ _).comp ((value_meas _).sub (value_meas _))
  have m₃ : Measurable w₃ := (wave_measurable _ _).comp (rgt_meas t _)
  have l₁ : Local (a - half t) (a + t ^ 76 - half t) w₁ := (lft_local ht a).map _
  have k₁ : Local (a - half t) (a + t ^ 76 - half t) d₁ := (lft_local ht a).map _
  have l₂ : Local (a + t ^ 76 - half t) (a + 2 * t ^ 76 - half t) w₂ :=
    (increment_local (x := a + t ^ 76 - half t) (y := a + 2 * t ^ 76 - half t)
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩).map _
  have l₃ : Local (a + 2 * t ^ 76 - half t) (a + 2 * t ^ 76 + half t) w₃ :=
    (rgt_local ht le_rfl).map _
  have x₁ : a - half t ≤ a + t ^ 76 - half t := by linarith
  have x₂ : a + t ^ 76 - half t ≤ a + 2 * t ^ 76 - half t := by linarith
  have x₃ : a + 2 * t ^ 76 - half t ≤ a + 2 * t ^ 76 + half t := by linarith
  have one : avg P Q (K (t ^ 120)) B w₂ = 1 := by
    have := avg_snd (P := P) hB (K (t ^ 120))
      (f := fun H => wave (t ^ 76) p (H (a + 2 * t ^ 76 - half t) - H (a + t ^ 76 - half t)))
      ((wave_measurable _ _).comp ((measurable_pi_apply _).sub (measurable_pi_apply _)))
    refine this.trans ?_
    have hm := wave_mean hB x₂ p
    rwa [show a + 2 * t ^ 76 - half t - (a + t ^ 76 - half t) = t ^ 76 by ring] at hm
  have two : t ^ 76 - half t + t ^ 76 + half t = 2 * t ^ 76 := by ring
  have wprod (x y z : ℝ) : wave (2 * t ^ 76) p (x + y + z) =
      wave (t ^ 76 - half t) p x * wave (t ^ 76) p y * wave (half t) p z := by
    rw [← two, wave_add, wave_add]
  constructor
  · have hψ := ψH (fun z => wave (2 * t ^ 76) p z.2) ((wave_measurable _ _).comp measurable_snd)
      fun x y => (wave_bound ht hp le_rfl y).trans (by linarith [abs_nonneg x])
    have hm := wave_mean hB (x := a) (y := a + 2 * t ^ 76) (by linarith) p
    rw [add_sub_cancel_left] at hm
    rw [hm] at hψ
    simp only [copyPair, wprod] at hψ
    rw [product_three hB ck cc law ind x₁ x₂ x₃ m₁ m₂ m₃ l₁ l₂ l₃, one, mul_one] at hψ
    exact hψ
  · have hψ := ψH (fun z => (Complex.I * z.1 + (2 * p * t ^ 76 : ℝ)) * wave (2 * t ^ 76) p z.2)
      ((((Complex.measurable_ofReal.comp measurable_fst).const_mul _).add_const _).mul
        ((wave_measurable _ _).comp measurable_snd))
      fun x y => factor_bound ht hp (by linarith) le_rfl le_rfl x y
    have hm := half_mean hB (x := a) (y := a + t ^ 76) (z := a + 2 * t ^ 76) (by linarith)
      (by linarith) p
    rw [add_sub_cancel_left, add_sub_cancel_left] at hm
    rw [hm] at hψ
    have mc (i : Fin 3) := pt_meas (Q := Q) hB (law i).aemeasurable_fst
    have b₁ (q : Pt) : ‖w₁ q‖ ≤ 3 := wave_bound ht hp (by linarith) _
    have b₂ (q : Pt) : ‖w₂ q‖ ≤ 3 := wave_bound ht hp (by linarith) _
    have b₃ (q : Pt) : ‖w₃ q‖ ≤ 3 := wave_bound ht hp (by linarith) _
    have L1 : Integrable (fun p' : T × S => |lft t a (copy 0 p'.1, B p'.2)|) (U.prod Q) := by
      refine ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_ |>.integrable one_le_two).abs
      rw [copy_norm hB (law 0) (lft_meas t a)]
      exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).1 (lft_L2 hB (M t ht) a)
    have L2 : Integrable (fun p' : T × S => |rgt t (a + t ^ 76) (copy 1 p'.1, B p'.2)|)
        (U.prod Q) := by
      refine ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_ |>.integrable one_le_two).abs
      rw [copy_norm hB (law 1) (rgt_meas t _)]
      exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).1 (rgt_L2 hB (M t ht) _)
    have I1 : Integrable (fun p' : T × S => d₁ (copy 0 p'.1, B p'.2) * w₂ (copy 1 p'.1, B p'.2) *
        w₃ (copy 2 p'.1, B p'.2)) (U.prod Q) := by
      refine (((L1.add (integrable_const 2)).const_mul 3).mul_const 9).mono'
        (((n₁.comp_aemeasurable (mc 0)).mul (m₂.comp_aemeasurable (mc 1))).mul
          (m₃.comp_aemeasurable (mc 2))).aestronglyMeasurable (.of_forall fun p' => ?_)
      have f := factor_bound ht hp (v := t ^ 76 - half t) (v' := t ^ 76 - half t) (by linarith)
        (by linarith) (by linarith) (lft t a (copy 0 p'.1, B p'.2)) (lft t a (copy 0 p'.1, B p'.2))
      rw [norm_mul, norm_mul, mul_assoc]
      refine mul_le_mul f ?_ (by positivity) ((norm_nonneg _).trans f)
      exact (mul_le_mul (b₂ _) (b₃ _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have I2 : Integrable (fun p' : T × S => w₁ (copy 0 p'.1, B p'.2) *
        midfac t p a (copy 1 p'.1, B p'.2) * w₃ (copy 2 p'.1, B p'.2)) (U.prod Q) := by
      refine (((L2.add (integrable_const 2)).const_mul 3).mul_const 9).mono'
        (((m₁.comp_aemeasurable (mc 0)).mul ((midfac_meas t p a).comp_aemeasurable (mc 1))).mul
          (m₃.comp_aemeasurable (mc 2))).aestronglyMeasurable (.of_forall fun p' => ?_)
      have f := factor_bound ht hp (v := half t) (v' := t ^ 76) h.le
        (by linarith) (by linarith) (rgt t (a + t ^ 76) (copy 1 p'.1, B p'.2))
        (B p'.2 (a + 2 * t ^ 76 - half t) - B p'.2 (a + t ^ 76 - half t))
      rw [norm_mul, norm_mul, mul_comm ‖w₁ _‖, mul_assoc]
      refine mul_le_mul f ?_ (by positivity) ((norm_nonneg _).trans f)
      exact (mul_le_mul (b₁ _) (b₃ _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have sum := integral_add I1 I2
    rw [product_three hB ck cc law ind x₁ x₂ x₃ n₁ m₂ m₃ k₁ l₂ l₃,
      product_three hB ck cc law ind x₁ x₂ x₃ m₁ (midfac_meas t p a) m₃ l₁
        (midfac_local ht p a) l₃, one, mul_one, midfac_mean hB ev ht (M t ht) hp a] at sum
    rw [zero_sub, norm_neg] at hψ
    refine le_of_eq_of_le (congrArg _ (sum.symm.trans ?_)) hψ
    refine integral_congr_ae (.of_forall fun p' => ?_)
    simp only [copyPair, wprod, d₁, w₁, w₂, w₃, midfac, dwave]
    push_cast
    ring

end TetrominoDeposition.Goe.Jump

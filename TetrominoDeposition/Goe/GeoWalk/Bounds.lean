/- Le Chen. Exponential moments for centered geometric walks in a fixed neighborhood of the
reference tilt. -/
module

public import TetrominoDeposition.Goe.GeoWalk.Sample
public import Mathlib.Probability.Moments.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology

namespace TetrominoDeposition.Goe.Geo.Tilt

private lemma single {d t : ℝ} (hd : m d ≤ 4) (ht : |t| ≤ 1/40) :
    Integrable (fun x => exp (t * (x - m d))) (geoLaw (ratio d)) ∧
    (∫ x, exp (t * (x - m d)) ∂geoLaw (ratio d)) ∈ Set.Icc 1 (exp (40*t^2)) := by
  have hm := m_pos d
  have ht1 : |t| ≤ 1 := by linarith
  have hb : 1/2 ≤ 1 - m d * (exp t - 1) := by
    have h : exp t - 1 ≤ 1/20 := by linarith [(abs_le.mp (abs_exp_sub_one_le ht1)).2]
    linarith [mul_le_mul_of_nonneg_left h hm.le]
  have hh : ratio d * exp t < 1 := by
    rw [ratio, div_mul_eq_mul_div, div_lt_one (by positivity)]
    linarith
  obtain ⟨hi, he⟩ := geoLaw_exp (bounds d).1.le (bounds d).2 hh
  have ef (x : ℝ) : exp (t * (x - m d)) = exp (t*x) * exp (-(m d * t)) := by
    rw [← exp_add]; congr 1; ring
  simp_rw [ef]
  refine ⟨hi.mul_const _, ?_⟩
  rw [integral_mul_const, he]
  have hf : (1 - ratio d) / (1 - ratio d * exp t) * exp (-(m d * t)) =
      exp (-(m d * t)) / (1 - m d * (exp t - 1)) := by
    have hx := sub_pos.mpr hh
    have hy : 0 < 1 - m d * (exp t - 1) := by linarith
    field_simp
    unfold ratio
    field_simp
    ring
  rw [hf]
  have hy : 0 < 1 - m d * (exp t - 1) := by linarith
  refine ⟨(le_div_iff₀ hy).mpr ?_, (div_le_iff₀ hy).mpr ?_⟩
  · linarith [add_one_le_exp (-(m d * t)), mul_le_mul_of_nonneg_left (add_one_le_exp t) hm.le]
  · have hmt : |-(m d * t)| ≤ 1 := by
      rw [abs_neg,abs_mul,abs_of_pos hm]
      linarith [mul_le_mul_of_nonneg_left ht hm.le]
    have h₂ : (m d * t)^2 ≤ 16*t^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have h₃ := (abs_le.mp (abs_exp_sub_one_sub_id_le hmt)).2
    rw [neg_sq] at h₃
    have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp
      (abs_exp_sub_one_sub_id_le ht1)).2 hm.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp (40*t^2)) hy.le)
    linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg t),
      mul_le_mul_of_nonneg_right hd (sq_nonneg t)]

lemma neighborhood (p : ℝ) :
    ∀ᶠ n in atTop, m (drift p n) ≤ 4 ∧ m (-drift p n) ≤ 4 := by
  have hc : Continuous m := by unfold m root; fun_prop
  exact ((hc.continuousAt.tendsto.comp (drift_limit p)).eventually
    (ge_mem_nhds (by norm_num [m, root_one]))).and
    ((hc.continuousAt.tendsto.comp (drift_limit p).neg).eventually
      (ge_mem_nhds (by norm_num [m, root_neg, root_one])))

lemma centered_mgf {p t : ℝ} {n : ℕ}
    (hn : m (drift p n) ≤ 4 ∧ m (-drift p n) ≤ 4) (ht : |t| ≤ 1/40) (i : ℤ) :
    Integrable (fun ω : Sample => exp (t * (ω (n,i) - drift p n))) (law p) ∧
    mgf (fun ω : Sample => ω (n,i) - drift p n) (law p) t ∈ Set.Icc 1 (exp (80*t^2)) := by
  let d := drift p n
  let f := fun x => exp (t * (x - m d))
  let g := fun x => exp (-t * (x - m (-d)))
  have := geoLaw_prob (bounds d).1.le (bounds d).2
  have := geoLaw_prob (bounds (-d)).1.le (bounds (-d)).2
  obtain ⟨hi,hl,hu⟩ := single hn.1 ht
  obtain ⟨hi',hl',hu'⟩ := single hn.2 (show |-t| ≤ 1/40 by rwa [abs_neg])
  have hf : Integrable (fun x : ℝ × ℝ => f x.1 * g x.2)
      ((geoLaw (ratio d)).prod (geoLaw (ratio (-d)))) := hi.mul_prod hi'
  have eq : m d - m (-d) = d := by unfold m; rw [root_neg]; ring
  have ident : (fun x : ℝ × ℝ => exp (t * (x.1 - x.2 - d))) =
      fun x => f x.1 * g x.2 := by
    funext x
    unfold f g
    rw [← exp_add]
    congr 1
    linear_combination t * eq
  have hd : HasLaw (fun x : ℝ × ℝ => x.1 - x.2) (geoStep (a p n) (b p n))
      ((geoLaw (ratio d)).prod (geoLaw (ratio (-d)))) := ⟨by fun_prop, rfl⟩
  have hh := H_law p n i
  simp only [H_diff] at hh
  let e := fun x => exp (t * (x-d))
  have hi₀ : Integrable e (geoStep (a p n) (b p n)) := by
    rw [geoStep, integrable_map_measure (by fun_prop) (by fun_prop)]
    change Integrable (fun x : ℝ × ℝ => exp (t * (x.1 - x.2 - d))) _
    rw [ident]
    exact hf
  refine ⟨hh.integrable_comp hi₀, ?_⟩
  change (∫ ω, e (ω (n,i)) ∂law p) ∈ _
  rw [show (∫ ω, e (ω (n,i)) ∂law p) =
      ∫ x, e (x.1-x.2) ∂(geoLaw (ratio d)).prod (geoLaw (ratio (-d))) from
        (hh.integral_comp hi₀.aestronglyMeasurable).trans
          (hd.integral_comp hi₀.aestronglyMeasurable).symm]
  unfold e
  rw [ident, integral_prod_mul]
  rw [neg_sq] at hu'
  refine ⟨one_le_mul_of_one_le_of_one_le hl hl', ?_⟩
  exact (mul_le_mul hu hu' (by linarith) (exp_pos _).le).trans
    (by rw [← exp_add]; apply le_of_eq; congr 1; ring)

end TetrominoDeposition.Goe.Geo.Tilt

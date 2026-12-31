/-
Le Chen. General jars. K2b4. Physical bias by Cell.deficit_of_doubling, followed by normalization.
-/
module

public import TetrominoDeposition.Sh.Speed.JarDoubling

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Speed

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ t : ℝ}

variable {D K s : ℝ}

lemma physical_bias (h : Inputs μ P N M) (hd : 1 ≤ D) (hm : MomentAt P N M u D)
    (z : ℤ) (t : Time) :
    (t:ℝ) * velocity P N M u - cellMean P N M u z t ≤ 4 * (24*D) * biasScale t := by
  have hp : 0 < D := lt_of_lt_of_le zero_lt_one hd
  apply deficit_of_doubling (m := cellMean P N M u z) (by positivity)
  · intro r
    exact doubling_bound hp r (fun _ hθ he => jar_doubling_exp h hm hθ he z r)
  · exact (lineScore_mean h z (initialWindow 0) .output u).2.1
  · exact meanRatio_limit h .output u z

lemma bias_rescale (hk : 1 ≤ K) (hs : 0 ≤ s) {t : Time} (ht : (t:ℝ) ≤ K * s) :
    biasScale t ≤ Real.sqrt (K * (1 + Real.log K / Real.log 2)) *
      Real.sqrt ((1+s) * Real.log (2+s)) := by
  have hp : 0 < K := by linarith
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hr := Real.log_nonneg hk
  have he := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 2+s by linarith)
  have hlog : Real.log (2+(t:ℝ)) ≤ (1 + Real.log K / Real.log 2) * Real.log (2+s) := by
    have h := Real.log_le_log (by positivity : 0 < 2+(t:ℝ))
      (show 2+(t:ℝ) ≤ K*(2+s) by linarith)
    rw [Real.log_mul hp.ne' (by positivity)] at h
    have hm := mul_le_mul_of_nonneg_left he (div_nonneg hr hl.le)
    rw [div_mul_cancel₀ _ hl.ne'] at hm
    linarith
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  exact (mul_le_mul (show 1+(t:ℝ) ≤ K*(1+s) by linarith) hlog
    (Real.log_nonneg (by linarith [t.coe_nonneg])) (by positivity)).trans_eq (by ring)

lemma exponent_rescale (hk : 1 ≤ K) (hs : 0 ≤ s) {t : Time} (ht : (t:ℝ) ≤ K * s)
    (hd : 1 ≤ D) {x : ℝ} (hx : 0 ≤ x) :
    1 / (K * (4*D^2)) * min (x^2/(1+s)) x ≤ min (x^2/(1+(t:ℝ))) x / (4*D^2) := by
  have hp : 0 < K := by linarith
  have hd' : 0 < D := by linarith
  rw [one_div, inv_mul_le_iff₀ (by positivity), mul_assoc, mul_div_cancel₀ _ (by positivity : 4*D^2 ≠ 0)]
  rw [mul_min_of_nonneg _ _ hp.le]
  apply le_min
  · refine (min_le_left _ _).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left (show 1+(t:ℝ) ≤ K*(1+s) by linarith)
      (sq_nonneg x)).trans_eq (by ring)
  · exact (min_le_right _ _).trans (le_mul_of_one_le_left hx hk)

universe w

theorem comparisonFromMoments : ComparisonFromMoments.{w} := by
  intro H μ _ hc U hU
  obtain ⟨D,hd,hm⟩ := H μ hc U hU
  let K := max 1 (chordClock μ)⁻¹
  have hk : 1 ≤ K := le_max_left _ _
  have hp : 0 < K := by linarith
  have hd' : 0 < D := by linarith
  let R := Real.sqrt (K * (1 + Real.log K / Real.log 2))
  let C := max 2 (4 * (24*D) * R)
  refine ⟨C, 1 / (K * (4*D^2)), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    by positivity, ?_⟩
  intro Ω _ P _ N M h s hs u hu z X m
  let t := chordTime μ s
  have he : (t:ℝ) = s / chordClock μ := Real.coe_toNNReal _ (div_nonneg hs hc.le)
  have ht : (t:ℝ) ≤ K * s := by
    rw [he, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hs
  have hscale : s * chordSpeed μ P N M u = (t:ℝ) * velocity P N M u := by
    rw [he, chordSpeed]; ring
  have ha : MomentAt P N M u D := hm Ω P N M h u hu
  refine ⟨fromZero_int h .output u z t, ?_, ?_, ?_⟩
  · rw [hscale,mul_comm]
    exact sub_nonneg.mpr (mean_below_speed h .output u z t)
  · rw [hscale]
    refine (physical_bias h hd ha z t).trans ?_
    have hb := mul_le_mul_of_nonneg_left (bias_rescale hk hs ht) (show 0 ≤ 4*(24*D) by positivity)
    rw [← mul_assoc (4 * (24 * D))] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  intro x hx
  refine (two_tails (X := fun ω => X ω - m) hd t.coe_nonneg hx (ha z t)).trans ?_
  apply mul_le_mul (le_max_left _ _) _ (Real.exp_pos _).le (by positivity)
  rw [Real.exp_le_exp,neg_div,neg_le_neg_iff]
  exact exponent_rescale hk hs ht hd hx

end TetrominoDeposition.Sh.Speed

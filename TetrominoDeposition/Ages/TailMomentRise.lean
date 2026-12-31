/-
Le Chen. Second moment of a single positive score above the speed line. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.TailMoment
public import TetrominoDeposition.Ages.ScoreLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {a c C u r z : ℝ}

lemma straight_tail_scale (hr : 0 < r) (hz : 1 ≤ z) :
    z ≤ min ((z * (1 + Real.sqrt r))^2 / r) (z * (1 + Real.sqrt r)) := by
  have hz₀ := zero_le_one.trans hz
  have h₁ : z*r ≤ (z * Real.sqrt r)^2 := by
    rw [mul_pow, Real.sq_sqrt hr.le]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hz two_ne_zero) hr.le
  refine le_min ((le_div_iff₀ hr).mpr (h₁.trans ?_))
    (le_mul_of_one_le_right hz₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  exact pow_le_pow_left₀ (mul_nonneg hz₀ (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hz₀) 2

lemma score_rise_tail_zero (hb : X.ScoreBounds a c C) (hc : 0 < c)
    (hu : |u| ≤ a+1) (hr : 0 < r) (z : ℝ) (hz : 1 ≤ z) :
    X.law.real {ω | z * (1 + Real.sqrt r) < max (X.score 0 r u 0 ω - r * X.speed u) 0} ≤
      2 * Real.exp (-c*z) := by
  have hn : 0 ≤ z * (1 + Real.sqrt r) :=
    mul_nonneg (zero_le_one.trans hz) (add_nonneg zero_le_one (Real.sqrt_nonneg _))
  have hm := ((hb.1 u hu).1 r hr.le).2.1
  have h := (hb.1 u hu).2.2.2 r hr _ hn
  refine (measureReal_mono ?_).trans (h.trans ?_)
  · intro ω hω
    change z * (1 + Real.sqrt r) < max (X.score 0 r u 0 ω - r * X.speed u) 0 at hω
    have hx : z * (1 + Real.sqrt r) < X.score 0 r u 0 ω - r * X.speed u :=
      lt_of_not_ge fun ht => hω.not_ge (max_le ht hn)
    exact (hx.trans_le (sub_le_sub le_rfl hm)).trans_le (le_abs_self _)
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (straight_tail_scale hr hz) (neg_nonpos.mpr hc.le))) zero_le_two

lemma score_rise_square_zero (hb : X.ScoreBounds a c C) (hc : 0 < c)
    (hu : |u| ≤ a+1) (hr : 0 < r) :
    Integrable (fun ω => (max (X.score 0 r u 0 ω - r * X.speed u) 0)^2) X.law ∧
    (∫ ω, (max (X.score 0 r u 0 ω - r * X.speed u) 0)^2 ∂X.law) ≤
      (tailMomentConstant c 2 * (1 + Real.sqrt r))^2 := by
  have hm : AEMeasurable (fun ω => max (X.score 0 r u 0 ω - r * X.speed u) 0) X.law :=
    ((((hb.1 u hu).1 r hr.le).1.aemeasurable).sub aemeasurable_const).max aemeasurable_const
  obtain ⟨_, hi, _, he⟩ := tail_moments hm (Eventually.of_forall fun _ => le_max_right _ _)
    hc (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg r)) (score_rise_tail_zero hb hc hu hr)
  exact ⟨hi, he⟩

/-- The same estimate holds at each site, without independence across sites. -/
lemma score_rise_square (h : LineInput.{v}) (hb : X.ScoreBounds a c C) (hc : 0 < c)
    (hu : |u| ≤ a+1) (hr : 0 < r) (y : ℤ) :
    Integrable (fun ω => (max (X.score 0 r u y ω - r * X.speed u) 0)^2) X.law ∧
    (∫ ω, (max (X.score 0 r u y ω - r * X.speed u) 0)^2 ∂X.law) ≤
      (tailMomentConstant c 2 * (1 + Real.sqrt r))^2 := by
  have hm : Measurable (fun t : ℝ => (max (t - r * X.speed u) 0)^2) := by fun_prop
  have hl := (X.score_law h 0 r u y).comp hm
  have hi := score_rise_square_zero hb hc hu hr
  exact ⟨hl.integrable_iff.mpr hi.1, hl.integral_eq.le.trans hi.2⟩

end TetrominoDeposition.Ages.Diagram

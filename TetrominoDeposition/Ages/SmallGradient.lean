/-
Le Chen. Linear width and the gradient bound for bounded horizons. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GradientAverageLaw
public import TetrominoDeposition.Ages.Cutoff
public import TetrominoDeposition.Ages.Envelope

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {a c C H γ M cap T θ u t R : ℝ}

/-- Either the slope reaches the cap or width is at most the duration. -/
lemma width_linear (hs : X.ScoreBounds a c C) (hv : X.SpeedInput a γ M)
    (hu : |u| ≤ a) (hc : 0 < cap) (hθ : θ < 1/4) (hT : 1 ≤ T) :
    X.width u θ cap T ≤ ((1+C)/cap+1)*T := by
  have hp := zero_lt_one.trans_le hT
  have he := envelope_pos (θ := θ) hs hu hT
  have hb := envelope_upper hs hu hT hθ
  have hC := nonneg_of_mul_nonneg_left (he.le.trans hb) (Real.sqrt_pos.mpr hp)
  have ht : Real.sqrt T ≤ T :=
    Real.sqrt_le_iff.mpr ⟨hp.le,by rw [sq]; exact le_mul_of_one_le_right hp.le hT⟩
  rw [width, slope, add_mul, one_mul, div_mul_eq_mul_div]
  rcases min_le_iff.mp (cutoff_lower hv hc hp he u) with h | h
  · refine (div_le_div_of_nonneg_left he.le hc h).trans ?_
    exact (div_le_div_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left ht hC)) hc.le).trans
      (le_add_of_nonneg_right hp.le)
  · refine (div_le_div_of_nonneg_left he.le (div_pos he hp) h).trans ?_
    rw [div_div_cancel₀ he.ne']
    exact le_add_of_nonneg_left (div_nonneg (mul_nonneg hC hp.le) hc.le)

lemma slope_reciprocal (hs : X.ScoreBounds a c C) (hv : X.SpeedInput a γ M)
    (hu : |u| ≤ a) (hc : 0 < cap) (hθ : 0 < θ) (hT : 1 ≤ T) (hR : T ≤ R) :
    1 ≤ (1/cap+R)*X.slope u θ cap T := by
  have hp := zero_lt_one.trans_le hT
  have hE := (Real.one_le_rpow hT hθ.le).trans (envelope_lower hs hu hT)
  have he := zero_lt_one.trans_le hE
  refine (div_le_iff₀ (cutoff_pos hv hc hp he u)).mp ?_
  rcases min_le_iff.mp (cutoff_lower hv hc hp he u) with h | h
  · exact (div_le_div_of_nonneg_left zero_le_one hc h).trans
      (le_add_of_nonneg_right (hp.le.trans hR))
  · have hb := (div_le_div_of_nonneg_right hE hp.le).trans h
    refine (div_le_div_of_nonneg_left zero_le_one (div_pos zero_lt_one hp) hb).trans ?_
    rw [one_div_div,div_one]
    exact hR.trans (le_add_of_nonneg_left (div_nonneg zero_le_one hc.le))

lemma gradient_trivial (h : LineInput.{v}) (hg : X.GradientInput a H)
    (hu : |u| ≤ a) (hT : 0 ≤ T) (ht : T ≤ t) : X.ageDistance u t T ≤ 2*H := by
  obtain ⟨hi,hb⟩ := (hg u hu).1 t (hT.trans ht)
  obtain ⟨hj,hc⟩ := (hg u hu).1 T hT
  have hm : Measurable (fun s : ℝ => |s-u|) :=
    continuous_abs.measurable.comp (measurable_id.sub measurable_const)
  have hl := X.gradient_time_law h u T (sub_nonneg.mpr ht)
  have hk := hl.integrable_iff.mpr hj
  have hs := integrable_const (μ := X.law) u
  rw [two_mul]
  refine le_trans ?_ (add_le_add hb ((hl.comp hm).integral_eq.le.trans hc))
  refine le_trans ?_ (integral_add (hi.sub hs).abs (hk.sub hs).abs).le
  refine integral_mono (hi.sub hk).abs ((hi.sub hs).abs.add (hk.sub hs).abs) ?_
  intro ω
  exact (abs_sub_le (X.gradient 0 t u 0 ω) u (X.gradient (t-T) T u 0 ω)).trans_eq
    (congrArg (_ + ·) (abs_sub_comm _ _))

lemma small_gradient (h : LineInput.{v}) (hs : X.ScoreBounds a c C)
    (hv : X.SpeedInput a γ M) (hg : X.GradientInput a H) (hu : |u| ≤ a)
    (hc : 0 < cap) (hθ : 0 < θ) (hT : 1 ≤ T) (ht : T ≤ t) (hR : T ≤ R) :
    X.ageDistance u t T ≤ 2*H*(1/cap+R)*X.slope u θ cap T := by
  have hb := gradient_trivial h hg hu (zero_le_one.trans hT) ht
  have hn : 0 ≤ X.ageDistance u t T := integral_nonneg fun _ => abs_nonneg _
  rw [mul_assoc (2*H)]
  exact hb.trans (le_mul_of_one_le_right (hn.trans hb) (slope_reciprocal hs hv hu hc hθ hT hR))

end TetrominoDeposition.Ages.Diagram

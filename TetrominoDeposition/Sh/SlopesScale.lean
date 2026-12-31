/-
Le Chen. P:sh-chord, A1: the scales for a speed that need not be even. Book, Chapter 20.
The lemmas of Cell/CappedWidth, EnvelopeGrowth, EnvelopeDuration, HeightOrder,
WidthComparison and TimeRatios without the hypothesis that v is even.
-/
module

public import TetrominoDeposition.Sh.SlopesWidth
public import TetrominoDeposition.Cell.ScaleRatiosClosure

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Sh.Link.Slope

open Cell Cell.Chord

variable {v : ℝ → ℝ} {A B a b u w x y z ω c h s t e d p k r q X Y : ℝ} {P : TailParameters}

lemma lifted_mono (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (hs : 0 < s) (hx : 0 < x) (hst : s ≤ t) (hxy : x ≤ y) :
    lifted v a w s x ≤ lifted v a w t y :=
  max_le_max le_rfl (width_mono hv hw hs hx hst hxy)

lemma lifted_up (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (hs : 0 < s) (hx : 0 < x) (hk : 1 ≤ k) :
    lifted v a w s (k*x) ≤ k * lifted v a w s x := by
  have hp := zero_lt_one.trans_le hk
  have h := width_mono hv hw hs (mul_pos hp hx) (le_mul_of_one_le_left hs.le hk) le_rfl
  rw [width_scale hv hw hs hx hp] at h
  exact max_le (one_le_mul_of_one_le_of_one_le hk (lifted_one _ _ _ _ _))
    (h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hp.le))

lemma lifted_down (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (hs : 0 < s) (hx : 0 < x) (hc : 0 < c) (hc' : c ≤ 1) (hy : c*x ≤ y) :
    c * lifted v a w s x ≤ lifted v a w (c*s) y := by
  have h := width_mono hv hw (mul_pos hc hs) (mul_pos hc hx) le_rfl hy
  rw [width_scale hv hw hs hx hc] at h
  unfold lifted
  rw [mul_max_of_nonneg _ _ hc.le,mul_one]
  exact max_le_max hc' h

lemma envelope_controlled (hP : P.Valid) (hv : ConvexOn ℝ univ v) (hw : |w| < a) (hs : 1 ≤ s) :
    Controlled (envelope P v a w s) P.ε := by
  have h₁ := amplitude_ge hP hw hs
  have h₂ := zero_le_one.trans h₁
  have ht := zero_lt_one.trans_le hs
  have hl (x : ℝ) := zero_le_one.trans (lifted_one v a w s x)
  refine ⟨by linarith [hP.room,hP.hδ],?_,?_,?_⟩
  · exact fun x _ => one_le_mul_of_one_le_of_one_le h₁
      (Real.one_le_rpow (lifted_one _ _ _ _ x) hP.hε.le)
  · intro x y hx hy
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hl x)
      (lifted_mono hv hw ht hx le_rfl hy) hP.hε.le) h₂
  intro x k hx hk
  have hh := Real.rpow_le_rpow (hl (k*x)) (lifted_up hv hw ht hx hk) hP.hε.le
  rw [Real.mul_rpow (zero_le_one.trans hk) (hl x)] at hh
  simp only [envelope_form]
  linarith [mul_le_mul_of_nonneg_left hh h₂]

lemma envelope_drop (hP : P.Valid) (hv : ConvexOn ℝ univ v) (hw : |w| < a) (hs : 1 ≤ s) (hx : 0 < x)
    (hc : 0 < c) (hc' : c ≤ 1) (hy : c*x ≤ y) :
    c^((1:ℝ)/2+P.δ+P.ε)*envelope P v a w s x ≤ envelope P v a w (c*s) y := by
  have ht := zero_lt_one.trans_le hs
  have hl := (amplitude_change hP hw ht hc hc').1
  have hr := lifted_down hv hw ht hx hc hc' hy
  have hp := zero_le_one.trans (lifted_one v a w s x)
  have hf := Real.rpow_le_rpow (mul_nonneg hc.le hp) hr hP.hε.le
  have h₁ := zero_le_one.trans (amplitude_ge hP hw hs)
  have h₂ := (mul_nonneg (Real.rpow_pos_of_pos hc _).le h₁).trans hl
  have hh := mul_le_mul hl hf (Real.rpow_nonneg (mul_nonneg hc.le hp) _) h₂
  rw [Real.mul_rpow hc.le hp] at hh
  simp only [envelope_form]
  rw [Real.rpow_add hc]
  linarith

lemma envelope_shrink (hP : P.Valid) (hv : ConvexOn ℝ univ v) (hw : |w| < a) (hs : 1 ≤ s)
    (hc : 0 < c) (hc' : c ≤ 1) (hy : 0 < y) (hy' : y ≤ x) :
    envelope P v a w (c*s) y ≤ c^((1:ℝ)/2-P.δ)*envelope P v a w s x := by
  have ht := zero_lt_one.trans_le hs
  have hl := (amplitude_change hP hw ht hc hc').2
  have hp := zero_le_one.trans (lifted_one v a w (c*s) y)
  have hr := lifted_mono hv hw (mul_pos hc ht) hy (mul_le_of_le_one_left ht.le hc') hy'
  have hf := Real.rpow_le_rpow hp hr hP.hε.le
  have h₁ := zero_le_one.trans (amplitude_ge hP hw hs)
  have hh := mul_le_mul hl hf (Real.rpow_nonneg hp _)
    (mul_nonneg (Real.rpow_pos_of_pos hc _).le h₁)
  simp only [envelope_form]
  linarith

lemma scale_solution (hP : P.Valid) (hv : ConvexOn ℝ univ v) (hw : |w| < a) (hs : 1 ≤ s)
    (hr : 1 ≤ r) :
    let S := heightScale P v a w s r
    1 ≤ S ∧ S = r*envelope P v a w s S :=
  root_exists (envelope_controlled hP hv hw hs) hr

lemma height_change (hP : P.Valid) (hv : ConvexOn ℝ univ v) (hw : |w| < a) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (hc : 0 < c) (hc' : c ≤ 1) (hs : 1 ≤ c*t) :
    let S := heightScale P v a w
    c^((1:ℝ)/2+P.δ+P.ε)*S t r ≤ S (c*t) r ∧
      S (c*t) r ≤ c^((1:ℝ)/2-P.δ)*S t r := by
  intro S
  obtain ⟨h₁,h₂⟩ := scale_solution hP hv hw ht hr
  obtain ⟨h₃,h₄⟩ := scale_solution hP hv hw hs hr
  have hx : 0 < S t r := zero_lt_one.trans_le h₁
  have hy : 0 < S (c*t) r := zero_lt_one.trans_le h₃
  have hp := zero_lt_one.trans_le hr
  have hf := envelope_controlled hP hv hw hs
  constructor
  · let k := c^((1:ℝ)/2+P.δ+P.ε)
    have hk : c ≤ k := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hc hc' hP.room
    have hg := envelope_drop hP hv hw ht hx hc hc' (mul_le_mul_of_nonneg_right hk hx.le)
    refine root_test hf hp (mul_pos (hc.trans_le hk) hx) ?_ hy h₄.ge
    change k*S t r ≤ _
    change S t r = r*envelope P v a w t (S t r) at h₂
    exact le_trans (le_of_eq (by rw [mul_left_comm r,← h₂] :
        k*S t r = r*(k*envelope P v a w t (S t r)))) (mul_le_mul_of_nonneg_left hg hp.le)
  let k := c^((1:ℝ)/2-P.δ)
  have hk : k ≤ 1 := Real.rpow_le_one hc.le hc' (by linarith [hP.room,hP.hε])
  have hb : 0 < k*S t r := mul_pos (Real.rpow_pos_of_pos hc _) hx
  have hg := envelope_shrink hP hv hw ht hc hc' hb (mul_le_of_le_one_left hx.le hk)
  refine root_test hf hp hy h₄.le hb ?_
  refine (mul_le_mul_of_nonneg_left hg hp.le).trans (le_of_eq ?_)
  change S t r = r*envelope P v a w t (S t r) at h₂
  change r*(k*envelope P v a w t (S t r)) = k*S t r
  rw [mul_left_comm,← h₂]

lemma compare_widths (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (ht : 0 < t) (hx : 0 < x) (hc : 0 < c)
    (hcx : c*x ≤ y) :
    c*width v a t w x ≤ width v a (c*t) w y ∧
    width v a (c*t) w y ≤ (y/x)*width v a t w x := by
  have hp := (mul_pos hc hx).trans_le hcx
  have hb := div_pos hp hx
  constructor
  · rw [← width_scale hv hw ht hx hc]
    exact width_mono hv hw (mul_pos hc ht) (mul_pos hc hx) le_rfl hcx
  rw [← width_scale hv hw ht hx hb,div_mul_cancel₀ _ hx.ne']
  exact width_mono hv hw (mul_pos hc ht) hp
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ hx).mpr hcx) ht.le) le_rfl

lemma scale_width_pos (hP : P.Valid) (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (hs : 1 ≤ s) (hr : 1 ≤ r) :
    0 < widthScale P v a w s r := by
  have hx := zero_lt_one.trans_le (scale_solution hP hv hw hs hr).1
  exact (div_pos hx ((abs_nonneg w).trans_lt hw)).trans_le
    (width_lower hv hw (zero_lt_one.trans_le hs) hx)

lemma envelope_ratios (hP : P.Valid) (hv : ConvexOn ℝ univ v) (hw : |w| < a) (hs : 1 ≤ s)
    (hr : 1 ≤ r)
    (hst : s ≤ t) :
    let S := heightScale P v a w
    let W := widthScale P v a w
    (s/t)^((1:ℝ)/2+P.δ+P.ε) ≤ S s r/S t r ∧
      S s r/S t r ≤ (s/t)^((1:ℝ)/2-P.δ) ∧ s/t ≤ W s r/W t r ∧ W s r/W t r ≤ S s r/S t r := by
  intro S W
  have ht := hs.trans hst
  have hp := zero_lt_one.trans_le ht
  have hc := div_pos (zero_lt_one.trans_le hs) hp
  have hc' := (div_le_one hp).mpr hst
  have ht' := div_mul_cancel₀ s hp.ne'
  have hh := height_change hP hv hw ht hr hc hc' (by rw [ht']; exact hs)
  dsimp only at hh
  rw [ht'] at hh
  have hx := zero_lt_one.trans_le (scale_solution hP hv hw ht hr).1
  have hk : s/t ≤ (s/t)^((1:ℝ)/2+P.δ+P.ε) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hc hc' hP.room
  have hb := compare_widths hv hw hp hx hc
    ((mul_le_mul_of_nonneg_right hk hx.le).trans hh.1)
  rw [ht'] at hb
  have hu := scale_width_pos hP hv hw ht hr
  exact ⟨(le_div_iff₀ hx).mpr hh.1,(div_le_iff₀ hx).mpr hh.2,
    (le_div_iff₀ hu).mpr hb.1,(div_le_iff₀ hu).mpr hb.2⟩

end TetrominoDeposition.Sh.Link.Slope

/-
Le Chen. P:sh-chord A3, Chapter 20. Absolute height bounds and the distance to the nearest end
of the interval. Adapted from Cell/ScaleFloor, ScaleMonotonicity, RelevantDistance,
RelevantHeight and NumericalHeight.
-/
module

public import TetrominoDeposition.Sh.MarkRanges.Tests

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkRanges

open Graphical Cell Cell.Chord

variable {v : ℝ → ℝ} {a w s t r T R : ℝ} {P : TailParameters}

lemma scale_baseline_of_convex (hP : P.Valid) (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (ht : 1 ≤ T) (hr : 1 ≤ r) :
    T^((1:ℝ)/2-P.δ) * (edgeDist a w)^(-P.τ) ≤ heightScale P v a w T r := by
  let S := heightScale P v a w T r
  have hu := Slope.scale_solution hP hv hw ht hr
  have hT := zero_lt_one.trans_le ht
  have hd : T^((1:ℝ)/2-P.δ) ≤ P.K*durationFactor P T := by
    have hz := hP.hζ
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ P.ζ*T^((1:ℝ)/2+P.δ))).trans
      (le_mul_of_one_le_left (zero_le_one.trans (duration_ge hP ht)) hP.hK)
  have hp := edge_pos hw
  have hf := amplitude_ge hP hw ht
  have h₁ : amplitude P a w T ≤ envelope P v a w T S :=
    le_mul_of_one_le_right (zero_le_one.trans hf)
      (Real.one_le_rpow (le_max_left 1 (width v a T w S)) hP.hε.le)
  have h₂ : envelope P v a w T S ≤ S :=
    (le_mul_of_one_le_left ((zero_le_one.trans hf).trans h₁) hr).trans_eq hu.2.symm
  exact (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hp.le _)).trans (h₁.trans h₂)

lemma scale_floor_of_convex (hP : P.Valid) (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (ht : 1 ≤ T) (hr : 1 ≤ r) :
    T^((1:ℝ)/2-P.δ) ≤ heightScale P v a w T r :=
  (le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans ht) _)
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (edge_pos hw)
      (min_le_left _ _) (neg_nonpos.mpr hP.hτ.le))).trans (scale_baseline_of_convex hP hv hw ht hr)

lemma coarse_ratios_of_convex (hP : P.Valid) (hv : ConvexOn ℝ univ v)
    (hw : |w| < a)
    (hs : 1 ≤ s) (hr : 1 ≤ r) (ht : s ≤ t) :
    let S := heightScale P v a w
    S s r ≤ S t r ∧ s*S t r ≤ t*S s r := by
  intro S
  have h := Slope.envelope_ratios hP hv hw hs hr ht
  have hp := zero_lt_one.trans_le hs
  have ht' := hp.trans_le ht
  have hx := div_pos hp ht'
  have hu := (div_le_one ht').mpr ht
  have hl : s/t ≤ S s r/S t r :=
    (show s/t ≤ (s/t)^((1:ℝ)/2+P.δ+P.ε) by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hx hu hP.room).trans h.1
  have hh : S s r/S t r ≤ 1 :=
    h.2.1.trans (Real.rpow_le_one hx.le hu (by linarith [hP.hε,hP.room]))
  have h₁ : 0 < S t r := zero_lt_one.trans_le (Slope.scale_solution hP hv hw (hs.trans ht) hr).1
  exact ⟨(div_le_one h₁).mp hh,((div_le_div_iff₀ ht' h₁).mp hl).trans_eq (mul_comm _ _)⟩

lemma coarse_window_of_convex (hP : P.Valid) (hv : ConvexOn ℝ univ v)
    (hw : |w| < a)
    (ht : 1 ≤ T) (hr : 1 ≤ r) (hR : 2 ≤ R)
    (hb : R ≤ T^((1:ℝ)/2000)) (hs : s ∈ Icc (T/R) (2*T)) :
    let S := heightScale P v a w
    S T r ≤ R*S s r ∧ S s r ≤ 2*S T r := by
  intro S
  have hu := window_time ht hR hb hs
  have hp := zero_lt_one.trans_le ht
  have hq := zero_lt_one.trans_le hu
  have h₁ : 0 < S T r := zero_lt_one.trans_le (Slope.scale_solution hP hv hw ht hr).1
  have h₂ : 0 < S s r := zero_lt_one.trans_le (Slope.scale_solution hP hv hw hu hr).1
  rcases le_total s T with hl|hl
  · obtain ⟨h,k⟩ := coarse_ratios_of_convex hP hv hw hu hr hl
    have hm := (div_le_iff₀ (by linarith : 0 < R)).mp hs.1
    refine ⟨(mul_le_mul_iff_right₀ hq).mp ?_,h.trans (by linarith)⟩
    exact k.trans ((mul_le_mul_of_nonneg_right hm h₂.le).trans_eq (mul_assoc _ _ _))
  obtain ⟨h,k⟩ := coarse_ratios_of_convex hP hv hw ht hr hl
  refine ⟨h.trans (le_mul_of_one_le_left h₂.le (by linarith)),(mul_le_mul_iff_right₀ hp).mp ?_⟩
  linarith only [k,mul_le_mul_of_nonneg_right hs.2 h₁.le]

lemma relevant_distance_of_convex (hP : P.Valid) (hv : ConvexOn ℝ univ v)
    (ht : 1 ≤ T) (hu : Relevant P v a w T r) :
    T^(-2*P.δ/P.τ) ≤ edgeDist a w := by
  have hd := edge_pos hu.1
  have hp := zero_lt_one.trans_le ht
  have hτ := hP.hτ
  have hb := (scale_baseline_of_convex hP hv hu.1 ht le_rfl).trans hu.2.1
  have hx : edgeDist a w ^ (-P.τ) ≤ T^(2*P.δ) := by
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hp ((1:ℝ)/2-P.δ))).mp
    rw [← Real.rpow_add hp,show (1:ℝ)/2-P.δ+2*P.δ = 1/2+P.δ by ring]
    exact hb
  apply (Real.rpow_le_rpow_iff_of_neg hd (Real.rpow_pos_of_pos hp (-2*P.δ/P.τ))
    (neg_lt_zero.mpr hτ)).mp
  rw [← Real.rpow_mul hp.le,show -2*P.δ/P.τ*(-P.τ) = 2*P.δ by field_simp]
  exact hx

lemma relevant_height_of_convex (hP : P.Valid) (hd : P.δ ≤ 1/10000) (hv : ConvexOn ℝ univ v)
    (ht : 1 ≤ T) (hu : Relevant P v a w T r) :
    heightScale P v a w T r ≤ T^((501:ℝ)/1000) := by
  obtain ⟨hw,h₁,hr,h₂⟩ := hu
  have hp := zero_lt_one.trans_le ht
  have hε : 1/(1-P.ε) ≤ 2 := by
    rw [div_le_iff₀ (by linarith [hP.room,hP.hδ])]
    linarith [hP.room,hP.hδ]
  have hm := (root_multiplier (Slope.envelope_controlled hP hv hw ht) le_rfl hr).2
  rw [mul_one] at hm
  have h₃ := (Real.rpow_le_rpow_of_exponent_le hr hε).trans
    (Real.rpow_le_rpow (zero_le_one.trans hr) h₂ (by norm_num))
  rw [← Real.rpow_mul hp.le] at h₃
  have h₄ := zero_le_one.trans (Slope.scale_solution hP hv hw ht (r:=1) le_rfl).1
  refine (hm.trans (mul_le_mul h₃ h₁ h₄ (by positivity))).trans ?_
  rw [← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)

lemma numerical_height_of_convex (hP : P.Valid) (hd : P.δ ≤ 1/10000) (hv : ConvexOn ℝ univ v)
    (ht : 1 ≤ T) (hu : Relevant P v a w T r)
    (hR : 2 ≤ R) (hb : R ≤ T^((1:ℝ)/2000)) (hs : s ∈ Icc (T/R) (2*T)) :
    T^((499:ℝ)/1000) ≤ heightScale P v a w s r ∧
    heightScale P v a w s r ≤ T^((502:ℝ)/1000) := by
  have hp := zero_lt_one.trans_le ht
  have ht' := window_time ht hR hb hs
  have hf := scale_floor_of_convex hP hv hu.1 ht hu.2.2.1
  have hh := relevant_height_of_convex hP hd hv ht hu
  have hx := zero_le_one.trans (Slope.scale_solution hP hv hu.1 ht' hu.2.2.1).1
  have hc := coarse_window_of_convex hP hv hu.1 ht hu.2.2.1 hR hb hs
  constructor
  · apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hp ((1:ℝ)/2000))).mp
    rw [← Real.rpow_add hp]
    exact (Real.rpow_le_rpow_of_exponent_le ht (by linarith :
      (1:ℝ)/2000 + 499/1000 ≤ 1/2-P.δ)).trans
      (hf.trans (hc.1.trans (mul_le_mul_of_nonneg_right hb hx)))
  refine (hc.2.trans (mul_le_mul (hR.trans hb) hh
    (zero_le_one.trans (Slope.scale_solution hP hv hu.1 ht hu.2.2.1).1) (by positivity))).trans ?_
  rw [← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)

end TetrominoDeposition.Sh.Link.MarkRanges

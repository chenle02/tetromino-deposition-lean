/-
Le Chen. T:sh-order, I3b. The second differences and local strict convexity of the bar
speed. Book, Chapter 20. Adapts Sh.Strict.SpeedBend.
-/
module

public import TetrominoDeposition.Sh.UprightStrict.AgeBound
public import TetrominoDeposition.Sh.UprightStrict.Slopes
public import TetrominoDeposition.Ages.SpeedInputScales
public import TetrominoDeposition.Ages.SpeedInputDeriv
public import TetrominoDeposition.Speed.StrictFromRays

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightStrict

open Graphical Cell Speed
open Ages.SpeedInputProof (bend exists_cell scales holder_of_bend)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {g : ℝ → ℝ}

/-- The spread at a late age is bounded through the recent clocks. -/
lemma spread_age (hg : SpeedIs.{u} g) (hN : Clocks P N) (b : ℝ) (z T : Time) (n : ℕ) {M : ℝ}
    (hM : ∀ i : ℤ, ∫ ω, |Upright.field N T b i ω - T * g b| ∂P ≤ M) :
    Upright.Growth.spread P N (z+T) b n ≤ 2 * M + n * ageGap P N b z T := by
  have hi := (hg Ω P N hN).2.1
  let F : Profile ℝ × Counts → ℝ := fun y => |flowOf y.2 y.1 T n - flowOf y.2 y.1 T 0 - b * n|
  have hF : Measurable F := continuous_abs.measurable.comp
    (((flowAt_measurable pathMaxima T n).sub (flowAt_measurable pathMaxima T 0)).sub_const _)
  have hcut := (cut_law pathMaxima hN (line b) z).comp hF
  have e : (fun ω => |Upright.field N (z+T) b 0 ω - Upright.field N (z+T) b n ω|) =ᵐ[P]
      F ∘ fun ω => (flowOf (N ω) (line b) z, later z (N ω)) := by
    filter_upwards [search_event hN] with ω hω
    rw [score_flow scoreMaxima hω.1, score_flow scoreMaxima hω.1, abs_sub_comm]
    simp only [F, Function.comp]
    rw [← flow_cut pathMaxima hω.1]
    congr 1
    push_cast
    ring
  have e2 : Upright.Growth.spread P N (z+T) b n =
      ∫ w : Ω × Ω, |aged N b z T n w - aged N b z T 0 w - b * n| ∂P.prod P :=
    (integral_congr_ae e).trans hcut.integral_eq
  let Y : Ω × Ω → ℝ := fun w => |Upright.field N T b n w.2 - T * g b| +
    |Upright.field N T b 0 w.2 - T * g b|
  have a1 (i : ℤ) : Integrable (fun w : Ω × Ω => |Upright.field N T b i w.2 - T * g b|)
      (P.prod P) := ((hi T b i).sub (integrable_const _)).abs.comp_snd P
  have a2 (i : ℤ) : ∫ w : Ω × Ω, |Upright.field N T b i w.2 - T * g b| ∂P.prod P ≤ M := by
    have k := integral_fun_snd (μ := P) (ν := P) (fun ω => |Upright.field N T b i ω - T * g b|)
    simp only [probReal_univ, one_smul] at k
    exact k.trans_le (hM i)
  have iS : Integrable (fun w => ∑ i ∈ Finset.range n, bondGap N b z T i w) (P.prod P) :=
    integrable_finsetSum _ fun i _ => bondGap_int hg hN b z T i
  have g2 := Measure.quasiMeasurePreserving_snd (μ := P) (ν := P) |>.ae (search_event hN)
  have pt : ∀ᵐ w ∂P.prod P, |aged N b z T n w - aged N b z T 0 w - b * n| ≤
      Y w + ∑ i ∈ Finset.range n, bondGap N b z T i w := by
    filter_upwards [g2] with w hw
    have tel : lead N b z T n w - lead N b z T 0 w =
        ∑ i ∈ Finset.range n, (lead N b z T (i+1) w - lead N b z T i w) := by
      have := Finset.sum_range_sub (fun i : ℕ => lead N b z T i w) n
      push_cast at this
      exact this.symm
    have k1 : |lead N b z T n w - lead N b z T 0 w| ≤
        ∑ i ∈ Finset.range n, bondGap N b z T i w := by
      rw [tel]; exact Finset.abs_sum_le_sum_abs _ _
    have s1 := score_flow (N := N) scoreMaxima hw.1 T b n
    have s0 := score_flow (N := N) scoreMaxima hw.1 T b 0
    have k2 : aged N b z T n w - aged N b z T 0 w - b * n =
        (Upright.field N T b n w.2 - T * g b) + (T * g b - Upright.field N T b 0 w.2) +
          (lead N b z T n w - lead N b z T 0 w) := by
      rw [s1, s0]
      simp only [lead, fresh]
      push_cast
      ring
    rw [k2]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_sub_comm (T * g b)]
    exact add_le_add le_rfl k1
  rw [e2]
  have iY : Integrable Y (P.prod P) := (a1 n).add (a1 0)
  have i0 : Integrable (fun w => |aged N b z T n w - aged N b z T 0 w - b * n|) (P.prod P) :=
    (((aged_int hg hN b z T n).1.sub (aged_int hg hN b z T 0).1).sub (integrable_const _)).abs
  refine (integral_mono_ae i0 (iY.add iS) pt).trans ?_
  have e3 : ∫ w, (Y w + ∑ i ∈ Finset.range n, bondGap N b z T i w) ∂P.prod P = _ :=
    integral_add iY iS
  have e4 : ∫ w, Y w ∂P.prod P = _ := integral_add (a1 n) (a1 0)
  have e5 := integral_finsetSum (μ := P.prod P) (Finset.range n)
    (f := fun (i : ℕ) w => bondGap N b z T i w) fun i _ => bondGap_int hg hN b z T i
  simp only [gap_site hN, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at e5
  refine e3.trans_le ?_
  rw [e4, e5]
  linarith [a2 n, a2 0]

/-- The I3a estimate at any site, with a common exponent for the choice of scales. -/
lemma site_power (mp : UprightMeanPower.{u}) (hg : SpeedIs.{u} g) :
    ∃ γ U C : ℝ, 0 < γ ∧ γ ≤ 1/8 ∧ 0 < U ∧ 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ t : Time, 1 ≤ t → ∀ x : ℝ, |x| ≤ U → ∀ i : ℤ,
        ∫ ω, |Upright.field N t x i ω - t * g x| ∂P ≤ C * (t:ℝ)^(1/2-γ) := by
  obtain ⟨γ, U, C, hγ, -, hU, hC, k⟩ := mp
  refine ⟨min γ (1/8), U/4, C, lt_min hγ (by norm_num), min_le_right _ _, by positivity, hC, ?_⟩
  intro Ω _ P _ N hN t ht x hx i
  have h := (k Ω P N hN t ht x hx).2
  rw [(hg Ω P N hN).1] at h
  let F : Counts → ℝ := fun n => |flowOf n (line x) t 0 - t * g x|
  have md : Measurable F := continuous_abs.measurable.comp
    (((flowAt_measurable pathMaxima t 0).comp (measurable_const.prodMk measurable_id)).sub_const _)
  calc
    _ = ∫ ω, F (shift i (N ω)) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [search_event hN] with ω hω
      rw [score_flow scoreMaxima hω.1]
      simp only [F, line_shift hω.1, zero_add, sub_eq_add_neg]
    _ = ∫ ω, F (N ω) ∂P := ((clock_shift hN i).comp md).integral_eq
    _ = ∫ ω, |Upright.field N t x 0 ω - t * g x| ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [search_event hN] with ω hω
      rw [score_flow scoreMaxima hω.1]
      simp [F]
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht) (sub_le_sub_left (min_le_left _ _) _))
      hC.le)

/-- **The bend.** The second differences of the speed at small steps near slope zero. -/
theorem bar_bend (growth : UprightGrowth.{u}) (stat : UprightStationary.{u})
    (mp : UprightMeanPower.{u}) (hg : SpeedIs.{u} g) :
    ∃ B γ r₀ : ℝ, 0 < B ∧ 0 < γ ∧ 0 < r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
        Clocks P N → ∀ u : ℝ, |u| ≤ B → ∀ r : ℝ, 0 < r → r ≤ r₀ → bend g r u ≤ r^γ * r := by
  obtain ⟨A, E, hA, hE, hage⟩ := age_bound stat growth.2.2 hg (U := 1) zero_le_one (K := 27) (by norm_num)
  obtain ⟨δ, U, Z', hδ, hδ1, hU, hZ', hsave⟩ := site_power mp hg
  obtain ⟨c, hc0, hlog⟩ := growth.1
  set Z := 2 * Z' with hZd
  have hZ : 0 < Z := by positivity
  set M := min 1 U with hM
  have hM0 : 0 < M := lt_min one_pos hU
  have hδ2 : δ < 1/2 := by linarith
  obtain ⟨T₀, hT₀, hsc⟩ := scales (α := 1) (ε := δ) (δ := δ) (c := c) (d₀ := c) (t₀ := 2)
    (s₀ := 1) (A := A) (E := E) (Z := Z) (q := 1) (κ := M/2) one_pos le_rfl hδ hδ1 le_rfl
    hδ2 hc0 hc0 hE hZ one_pos (by positivity)
  have hb : 0 < (1-δ)/2 := by linarith
  have hT00 : 0 < T₀ := by linarith
  refine ⟨M/2, δ/4/((1-δ)/2), T₀^(-((1-δ)/2)), by positivity, by positivity,
    Real.rpow_pos_of_pos hT00 _, fun Ω _ P _ N hN u hu ρ hρ hρ1 => ?_⟩
  -- the age T that belongs to the step ρ
  obtain ⟨T, hT, hTρ⟩ : ∃ T : ℝ, T₀ ≤ T ∧ T^(-((1-δ)/2)) = ρ := by
    refine ⟨ρ^(-((1-δ)/2)⁻¹), ?_, ?_⟩
    · have h := Real.rpow_le_rpow_of_nonpos hρ hρ1 (z := -((1-δ)/2)⁻¹) (by
        rw [neg_nonpos]; positivity)
      rwa [← Real.rpow_mul hT00.le, neg_mul_neg, mul_inv_cancel₀ hb.ne', Real.rpow_one] at h
    · rw [← Real.rpow_mul hρ.le, neg_mul_neg, inv_mul_cancel₀ hb.ne', Real.rpow_one]
  have hT1 : 1 ≤ T := hT₀.trans hT
  have hT0 : 0 < T := by linarith
  have hm : ρ^(δ/4/((1-δ)/2)) = T^(-(δ/4)) := by
    rw [← hTρ, ← Real.rpow_mul hT0.le]
    have h1ε : 1-δ ≠ 0 := fun h => by linarith
    congr 1
    field_simp
  obtain ⟨k1, -, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hsc T hT
  simp only [hTρ, div_one] at k3 k4 k6 k7 k9 k10
  rw [hm]
  by_contra hcon
  have hm0 : 0 < T^(-(δ/4)) := Real.rpow_pos_of_pos hT0 _
  obtain ⟨es, hi, -, -, -, conv, lip, -⟩ := hg Ω P N hN
  have hmid (x : ℝ) : 2 * g x ≤ g (x+ρ) + g (x-ρ) := by
    have := conv.2 (mem_univ (x+ρ)) (mem_univ (x-ρ))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show 1/2*(x+ρ) + 1/2*(x-ρ) = x by ring] at this
    linarith
  obtain ⟨b, m, h1, h2, h3, h4⟩ := exists_cell (g := g) hρ hm0
    (fun x => by simp only [bend]; linarith [hmid x])
    (fun x => by
      have a1 := (abs_le.1 (lip (x+ρ) x)).2
      have a2 := (abs_le.1 (lip (x-ρ) x)).2
      rw [add_sub_cancel_left, abs_of_pos hρ] at a1
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hρ] at a2
      simp only [bend]; linarith) (not_le.1 hcon).le
  have hbM : |b| + 3*ρ ≤ M := by
    have := abs_sub_abs_le_abs_sub b u
    linarith
  have hbU : |b| ≤ U := by linarith [min_le_right 1 U]
  set s := T^(2/δ) with hsdef
  set n := ⌊T^(1-3*δ/2)⌋₊ with hn
  -- real ages as times
  let T' : Time := ⟨T, hT0.le⟩
  let z' : Time := ⟨s - T, by linarith⟩
  have eT : (T' : ℝ) = T := rfl
  have es' : ((z' + T' : Time) : ℝ) = s := by
    change s - T + T = s; ring
  have hT1' : (1:Time) ≤ T' := hT1
  have hs1 : 1 ≤ s := hT1.trans k1
  have hd := hage Ω P N hN b ρ m T' ⟨hρ, lt_of_lt_of_le hm0 h1, hmid, h3, h4⟩
    (hbM.trans (min_le_left _ _)) hT1' (k5.trans (by rw [eT]; gcongr))
    (k6.trans (by rw [eT]; gcongr)) z'
  have hF (t : Time) (ht : 1 ≤ t) (i : ℤ) :
      ∫ ω, |Upright.field N t b i ω - t * g b| ∂P ≤ Z' * (t:ℝ)^(1/2-δ) :=
    hsave Ω P N hN t ht b hbU i
  have hs1' : (1:Time) ≤ z' + T' := by
    have : (1:ℝ) ≤ ((z' + T' : Time) : ℝ) := by rw [es']; exact hs1
    exact_mod_cast this
  have hL : Upright.Growth.mad P N (z'+T') b ≤ Z * s^(1/2-δ) := by
    have f := hF (z'+T') hs1' 0
    rw [es'] at f
    set a := s * g b
    have j1 : Integrable (fun ω => |Upright.field N (z'+T') b 0 ω - a|) P :=
      ((hi (z'+T') b 0).sub (integrable_const _)).abs
    have j2 : |a - Upright.Growth.mean P N (z'+T') b| ≤ Z' * s^(1/2-δ) := by
      have e : Upright.Growth.mean P N (z'+T') b - a = ∫ ω, (Upright.field N (z'+T') b 0 ω - a) ∂P := by
        rw [integral_sub (hi (z'+T') b 0) (integrable_const _)]
        simp [Upright.Growth.mean]
      rw [abs_sub_comm, e]
      exact abs_integral_le_integral_abs.trans f
    calc Upright.Growth.mad P N (z'+T') b
        ≤ ∫ ω, (|Upright.field N (z'+T') b 0 ω - a| + |a - Upright.Growth.mean P N (z'+T') b|) ∂P :=
          integral_mono ((hi (z'+T') b 0).sub (integrable_const _)).abs
            (j1.add (integrable_const _)) fun ω => abs_sub_le _ _ _
      _ = (∫ ω, |Upright.field N (z'+T') b 0 ω - a| ∂P) + |a - Upright.Growth.mean P N (z'+T') b| := by
          rw [integral_add j1 (integrable_const _)]; simp
      _ ≤ _ := by rw [hZd]; linarith
  have hL0 : 0 ≤ Upright.Growth.mad P N (z'+T') b := integral_nonneg fun _ => abs_nonneg _
  have hJ0 : 0 ≤ Upright.Growth.spread P N (z'+T') b n := integral_nonneg fun _ => abs_nonneg _
  set J := (2 * (Z * T^(1/2-δ)) + n * (E * ρ)) with hJd
  have hJ : Upright.Growth.spread P N (z'+T') b n ≤ J := by
    refine (spread_age hg hN b z' T' n (hF T' hT1')).trans ?_
    have a3 : (n:ℝ) * ageGap P N b z' T' ≤ n * (E * ρ) := by gcongr
    have a4 : 0 ≤ Z' * T^(1/2-δ) := by positivity
    rw [hJd, hZd, eT]
    linarith
  have h2s : (2:Time) ≤ z' + T' := by
    have : (2:ℝ) ≤ ((z' + T' : Time) : ℝ) := by rw [es']; exact k3
    exact_mod_cast this
  have hlow := (hlog Ω P N hN (z'+T') h2s b).1 n (by omega) (by
    rw [es', le_div_iff₀ (by positivity)]
    refine le_trans ?_ k9
    gcongr)
  rw [es'] at hlow
  have hl1 : 1 ≤ Real.log (2+s) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  rw [div_le_iff₀ (by linarith)] at hlow
  have a1 : Upright.Growth.spread P N (z'+T') b n *
      (1 + Upright.Growth.spread P N (z'+T') b n) ≤ J * (1+J) := by
    gcongr
  have a2 : J * (1+J) * Real.log (2+s) ≤ J * (1+J) * Real.log (2+s)^2 := by
    have : 0 ≤ J := hJ0.trans hJ
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  have a3 := mul_le_mul_of_nonneg_right a1 (show 0 ≤ Real.log (2+s) by linarith)
  linarith

/-- The speed is strictly convex with a Hölder derivative near slope zero. -/
theorem speed_bent (growth : UprightGrowth.{u}) (stat : UprightStationary.{u})
    (mp : UprightMeanPower.{u}) (rays : AffineRays g) (hg : SpeedIs.{u} g) :
    ∃ a β C : ℝ, 0 < a ∧ 0 < β ∧ 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
        Clocks P N → Bent g (deriv g) (-(4*a)) (4*a) C β := by
  obtain ⟨B, γ, r₀, hB, hγ, hr₀, h⟩ := bar_bend growth stat mp hg
  have hr' : 0 < r₀^γ := Real.rpow_pos_of_pos hr₀ _
  set C := 2 + 2/r₀^γ with hCd
  have hC0 : 0 < C := by positivity
  -- a band where the derivative is at most one half
  set h₁ := min B ((1/(2*C))^(1/γ)) with hh
  have h₁0 : 0 < h₁ := lt_min hB (by positivity)
  have hsmall : C * h₁^γ ≤ 1/2 := by
    have : h₁^γ ≤ 1/(2*C) := by
      refine (Real.rpow_le_rpow h₁0.le (min_le_right _ _) hγ.le).trans (le_of_eq ?_)
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
    calc C * h₁^γ ≤ C * (1/(2*C)) := mul_le_mul_of_nonneg_left this hC0.le
      _ = 1/2 := by field_simp
  set h₀ := h₁/4 with hh0
  have h₀0 : 0 < h₀ := by positivity
  refine ⟨h₀/4, γ, C, by positivity, hγ, hC0, fun Ω _ P _ N hN => ?_⟩
  obtain ⟨-, -, -, -, even, conv, lip, low⟩ := hg Ω P N hN
  have hd := holder_of_bend conv lip hγ hr₀ (h Ω P N hN)
  rw [show 4 * (h₀/4) = h₀ by ring]
  have b1 : h₁ ≤ B := min_le_left _ _
  have inB {x : ℝ} (hx : x ∈ Icc (-h₀) h₀) : |x| ≤ B := (abs_le.2 hx).trans (by linarith)
  have der (x : ℝ) (hx : x ∈ Icc (-h₀) h₀) : HasDerivAt g (deriv g x) x :=
    (hd x (inB hx)).1.hasDerivAt
  have hold (x : ℝ) (hx : x ∈ Icc (-h₀) h₀) (y : ℝ) (hy : y ∈ Icc (-h₀) h₀) :
      |deriv g x - deriv g y| ≤ C * |x-y|^γ := (hd x (inB hx)).2 y (inB hy)
  have z0 : (0:ℝ) ∈ Icc (-h₀) h₀ := ⟨by linarith, h₀0.le⟩
  have d0 : deriv g 0 = 0 := by
    have k := deriv_comp_neg g 0
    rw [show (fun x => g (-x)) = g from funext even, neg_zero] at k
    linarith
  have rise : g h₁ - g 0 ≤ h₁/2 := by
    have hB1 : |h₁| ≤ B := by rw [abs_of_pos h₁0]; exact b1
    obtain ⟨p1, p2⟩ := hd h₁ hB1
    have k := conv.slope_le_of_hasDerivAt (mem_univ 0) (mem_univ h₁) h₁0 p1.hasDerivAt
    rw [slope_def_field, sub_zero, div_le_iff₀ h₁0] at k
    have q := p2 0 (by rw [abs_zero]; exact hB.le)
    rw [d0, sub_zero, sub_zero, abs_of_pos h₁0] at q
    have q2 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (q.trans hsmall)) h₁0.le
    linarith
  have strict : StrictConvexOn ℝ (Icc (-h₀) h₀) g :=
    strict_of_rays conv even (fun x => by linarith [low x]) rays h₀0.le
      (show h₀ < h₁ by rw [hh0]; linarith) (by rw [hh0]; linarith)
  exact ⟨strict, der, hold⟩

end TetrominoDeposition.Sh.UprightStrict

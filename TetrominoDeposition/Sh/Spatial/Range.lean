/-
Le Chen. D. For each fixed spatial distance, the variance increment estimate
eventually covers every smaller distance.
-/
module

public import TetrominoDeposition.Sh.Spatial.Past

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorMoment

open Graphical
open Cell (initialWindow)
open Speed

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma mean_deviation {X : Ω → ℝ} (hx : Integrable X P) (z : ℝ) :
    (∫ ω, |X ω - ∫ a, X a ∂P| ∂P) ≤ 2 * ∫ ω, |X ω - z| ∂P := by
  have h := norm_integral_le_integral_norm (μ:=P) (fun ω => X ω - z)
  rw [integral_sub hx (integrable_const z),integral_const,probReal_univ,one_smul] at h
  simp only [Real.norm_eq_abs] at h
  have aux (ω) : |X ω - ∫ a, X a ∂P| ≤ |X ω - z| + |(∫ a, X a ∂P) - z| := by
    rw [abs_sub_comm (∫ a, X a ∂P) z]
    exact abs_sub_le _ _ _
  refine (integral_mono ((hx.sub (integrable_const _)).abs)
    (((hx.sub (integrable_const z)).abs).add (integrable_const _)) aux).trans ?_
  rw [integral_add' (hx.sub (integrable_const z)).abs (integrable_const _),integral_const,
    probReal_univ,one_smul]
  simp only [Pi.sub_apply]
  linarith

lemma mad_column (hm : SquareConversion) (hn : Clocks P N) {t : Time}
    (hi : ∀ i, Integrable (anchorScore N t 0 i) P)
    (hy : Integrable (tiltedColumn N t 0) P) :
    anchorMad P N t 0 ≤ (∫ ω, |tiltedColumn N t 0 ω - t *
      Cell.velocity P N (fun _ _ => (10,false)) 0| ∂P) +
      2 * ∫ ω, |anchorScore N t 0 (-1) ω - anchorScore N t 0 0 ω| ∂P := by
  let v := Cell.velocity P N (fun _ _ => (10,false)) 0
  let z := (t:ℝ)*v
  have he := mean_deviation (hi 0) (z/2)
  have hu : (∫ ω, 2*|anchorScore N t 0 0 ω - z/2| ∂P) ≤
      ∫ ω, |tiltedColumn N t 0 ω - z| +
        2 * |anchorScore N t 0 (-1) ω - anchorScore N t 0 0 ω| ∂P := by
    refine integral_mono_ae (((hi 0).sub (integrable_const (z/2))).abs.const_mul _)
      ((hy.sub (integrable_const z)).abs.add (((hi (-1)).sub (hi 0)).abs.const_mul _)) ?_
    filter_upwards [(depth_and_good hn).2] with ω hω
    have e : tiltedColumn N t 0 ω =
        2 * max (anchorScore N t 0 (-1) ω) (anchorScore N t 0 0 ω) := by
      simpa only [tiltedColumn,anchorScore,Cell.scoreFromZero,mul_zero,sub_zero,
        zero_sub,neg_zero,max_self] using ((hm (N ω) hω).2 t 0 0).2
    rw [e]
    rcases le_total (anchorScore N t 0 (-1) ω) (anchorScore N t 0 0 ω) with h|h
    · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
      cases le_total (anchorScore N t 0 0 ω) (z/2) with
      | inl hl => rw [abs_of_nonpos (sub_nonpos.mpr hl)]; linarith [neg_le_abs (2 * anchorScore N t 0 0 ω-z)]
      | inr hl => rw [abs_of_nonneg (sub_nonneg.mpr hl)]; linarith [le_abs_self (2 * anchorScore N t 0 0 ω-z)]
    · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
      cases le_total (anchorScore N t 0 0 ω) (z/2) with
      | inl hl => rw [abs_of_nonpos (sub_nonpos.mpr hl)]; linarith [neg_le_abs (2 * anchorScore N t 0 (-1) ω-z)]
      | inr hl => rw [abs_of_nonneg (sub_nonneg.mpr hl)]; linarith [le_abs_self (2 * anchorScore N t 0 (-1) ω-z)]
  have my : Integrable (fun ω => |tiltedColumn N t 0 ω - z|) P :=
    (hy.sub (integrable_const z)).abs
  have md : Integrable (fun ω => 2 * |anchorScore N t 0 (-1) ω - anchorScore N t 0 0 ω|) P :=
    ((hi (-1)).sub (hi 0)).abs.const_mul _
  rw [integral_const_mul,integral_add my md,integral_const_mul] at hu
  exact he.trans hu

lemma mad_range (hm : SquareConversion) (ha : AnchorLaws.{u}) (hg : AnchorSpeedShape.{u})
    (hu : TiltedColumnMean.{u}) {C : ℝ → ℝ} (hf : AnchorFlatMoments.{u} C)
    (hn : Clocks P N) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∀ᶠ t : Time in atTop, (n:ℝ) ≤ c * t / (1 + anchorMad P N t 0)^2 := by
  obtain ⟨γ, U, K, hγ,hγ',hU,hK,H⟩ := hu
  obtain ⟨_,g⟩ := hg
  let D := 1 + K + 2 * |C 1|
  have hD : 0 < D := by unfold D; positivity
  have ht : Tendsto (fun t : Time => (t:ℝ)^(2*γ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [eventually_ge_atTop (1:Time),ht.eventually_ge_atTop (n*D^2/c)] with t ht1 hlarge
  have tr : (1:ℝ) ≤ t := by exact_mod_cast ht1
  have t0 : (0:ℝ) < t := by linarith
  have hi := (g Ω P N hn).2.1 t 0
  obtain ⟨hY,hbound⟩ := H Ω P N hn t ht1 0 (by simpa using hU.le)
  have h := mad_column hm hn hi hY
  have hd := ((reflect_diff ha hn t).comp (show Measurable (abs : ℝ → ℝ) from continuous_abs.measurable)).integral_eq
  simp only [Function.comp_def] at hd
  have h1 := hf 1 le_rfl 1 le_rfl Ω P N hn t (zero_lt_one.trans_le ht1)
  norm_num at h1
  have hmeas := h1.1.aestronglyMeasurable
  rw [lpNorm_one_eq_integral_norm hmeas] at h1
  simp only [Real.norm_eq_abs] at h1
  have hL : 1 + anchorMad P N t 0 ≤ D * (t:ℝ)^(1/2-γ) := by
    have hpow := Real.one_le_rpow tr (show (0:ℝ) ≤ 1/2-γ by linarith)
    unfold D
    rw [hd] at h
    nlinarith [h1.2,le_abs_self (C 1),abs_nonneg (C 1)]
  have hL0 : 0 < 1 + anchorMad P N t 0 :=
    add_pos_of_pos_of_nonneg one_pos (integral_nonneg fun _ => abs_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0.le hL 2) (Nat.cast_nonneg n)).trans ?_
  have hl := (div_le_iff₀ hc).mp hlarge
  rw [mul_pow,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans_eq ?_
  rw [mul_comm _ c,mul_assoc,← Real.rpow_mul_natCast t0.le,← Real.rpow_add t0]
  norm_num
  ring_nf
  simp

end TetrominoDeposition.Sh.AnchorMoment

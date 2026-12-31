/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Range.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Past

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.UprightSpatial.Moments

open Graphical Upright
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

/-- I3a bounds the mean absolute deviation directly in the bar units. -/
lemma mad_range (hu : UprightMeanPower.{u})
    (hn : Clocks P N) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∀ᶠ t : Time in atTop, (n:ℝ) ≤ c * t / (1 + Growth.mad P N t 0)^2 := by
  obtain ⟨γ, U, K, hγ,hγ',hU,hK,H⟩ := hu
  let D := 1 + 2*K
  have hD : 0 < D := by unfold D; positivity
  have ht : Tendsto (fun t : Time => (t:ℝ)^(2*γ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [eventually_ge_atTop (1:Time),ht.eventually_ge_atTop (n*D^2/c)] with t ht1 hlarge
  have tr : (1:ℝ) ≤ t := by exact_mod_cast ht1
  have t0 : (0:ℝ) < t := by linarith
  obtain ⟨hY,hbound⟩ := H Ω P N hn t ht1 0 (by simp; positivity)
  have h := mean_deviation hY ((t:ℝ) * Growth.speed P N 0)
  have hL : 1 + Growth.mad P N t 0 ≤ D * (t:ℝ)^(1/2-γ) := by
    have hpow := Real.one_le_rpow tr (show (0:ℝ) ≤ 1/2-γ by linarith)
    unfold D Growth.mad Growth.mean
    linarith only [h,hpow,hbound]
  have hL0 : 0 < 1 + Growth.mad P N t 0 :=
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

end TetrominoDeposition.Sh.UprightSpatial.Moments

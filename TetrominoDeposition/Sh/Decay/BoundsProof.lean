/-
Le Chen. T:sh-order. Proof of DeviationFromInputs, E:sh-scales-7. Book, Chapter 20,
with E:sh-equilibrium-U0 for the upper bound.
-/
module

public import TetrominoDeposition.Sh.Decay.BoundsTarget
import TetrominoDeposition.Sh.Spatial.Range
import TetrominoDeposition.Sh.AnchorLawsProof
import TetrominoDeposition.Sh.Columns
import TetrominoDeposition.Sh.Scores
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Sh.Decay

open Graphical
open Cell (initialWindow)
open Speed

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- An exponential tail beyond one bounds the first absolute moment. -/
lemma mean_of_tail {X : Ω → ℝ} {C c : ℝ} (hX : Integrable X P) (hC : 0 < C) (hc : 0 < c)
    (h : ∀ x : ℝ, 1 ≤ x → P.real {ω | x < |X ω|} ≤ C * Real.exp (-(c * x))) :
    ∫ ω, |X ω| ∂P ≤ 1 + C / c := by
  have h₁ : IntegrableOn ((Iic (1 : ℝ)).indicator fun _ => (1 : ℝ)) (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
    exact integrableOn_const (by simp)
  have h₂ : IntegrableOn (fun x : ℝ => C * Real.exp (-c * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul C
  have e₁ : ∫ x in Ioi (0 : ℝ), (Iic (1 : ℝ)).indicator (fun _ => (1 : ℝ)) x = 1 := by
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioi]
    simp
  have e₂ : ∫ x in Ioi (0 : ℝ), C * Real.exp (-c * x) = C / c := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hc)]
    simp [div_eq_mul_inv]
  rw [hX.abs.integral_eq_integral_meas_lt (Eventually.of_forall fun _ => abs_nonneg _),
    ← e₁, ← e₂, ← integral_add h₁ h₂]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
    (h₁.add h₂) (Eventually.of_forall fun x => ?_)
  have p : 0 < C * Real.exp (-c * x) := by positivity
  rcases le_total x 1 with hx | hx
  · simp only [indicator_of_mem (mem_Iic.mpr hx)]
    exact measureReal_le_one.trans (by linarith)
  · have q : 0 ≤ (Iic (1 : ℝ)).indicator (fun _ => (1 : ℝ)) x :=
      indicator_nonneg (fun _ _ => zero_le_one) x
    have r := h x hx
    rw [← neg_mul] at r
    beta_reduce
    linarith

omit [MeasurableSpace Ω] in
/-- The flat gradient at the bond between 0 and 1 is a difference of scores. -/
lemma bond_eq {ω : Ω} (hω : good (N ω)) (t : Time) :
    anchorBond N t 0 0 ω = anchorScore N t 0 1 ω - anchorScore N t 0 0 ω := by
  have e (i : ℤ) : xi 1 (N ω) t 0 i = anchorScore N t 0 i ω := by
    simpa only [xi, anchorScore, initialWindow, zero_mul, sub_zero] using
      (scoreMaxima 1 ⟨zero_le_one, le_rfl⟩ (N ω) hω full i (initialWindow t) 0).1
  rw [anchorBond, grad, zero_add, e, e]

/-- The flat gradient has a mean bounded in the age. -/
lemma step_mean {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (hn : Clocks P N) (t : Time)
    (hi : ∀ i, Integrable (anchorScore N t 0 i) P)
    (h : ∀ x : ℝ, 1 ≤ x → P.real {ω | x < |anchorBond N t 0 0 ω|} ≤ C * Real.exp (-(c * x))) :
    ∫ ω, |anchorScore N t 0 (-1) ω - anchorScore N t 0 0 ω| ∂P ≤ 1 + C / c := by
  have ae : ∀ᵐ ω ∂P, anchorBond N t 0 0 ω = anchorScore N t 0 1 ω - anchorScore N t 0 0 ω := by
    filter_upwards [(depth_and_good hn).2] with ω hω using bond_eq hω t
  have hd := ((AnchorMoment.reflect_diff Anchor.anchorLaws hn t).comp
    (show Measurable (abs : ℝ → ℝ) from continuous_abs.measurable)).integral_eq
  simp only [Function.comp_def] at hd
  rw [hd]
  refine mean_of_tail ((hi 1).sub (hi 0)) hC hc fun x hx => ?_
  refine le_of_eq_of_le (measureReal_congr ?_) (h x hx)
  filter_upwards [ae] with ω e
  exact Iff.of_eq (congrArg (fun y => x < |y|) e.symm)

/-- **DeviationFromInputs.** E1 gives the lower bound, E:sh-equilibrium-U0 and the gradient tail
of E3 the upper one. -/
theorem deviationFromInputs : DeviationFromInputs.{u} := by
  rintro ⟨⟨c₀, hc₀, low⟩, ⟨_, speed⟩, _⟩ ⟨⟨γ, U, C, hγ, hγ', hU, hC, column⟩, near⟩
  obtain ⟨a, _, K, k, _, ha, _, hK, hk, tail, _⟩ := near
  refine ⟨γ, min c₀ (1 / 2), 1 + C + 2 * (1 + K / k), hγ, by linarith, by positivity,
    by positivity, ?_⟩
  intro Ω _ P _ N hn T hT
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hL : 0 ≤ anchorMad P N T 0 := integral_nonneg fun _ => abs_nonneg _
  have hl : 1 ≤ Real.log (2 + T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  have hr : 0 ≤ (T : ℝ) / Real.log (2 + T) := by positivity
  constructor
  · rcases le_total 2 T with h | h
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hr _)).trans
        (low Ω P N hn T h 0).2
    · have h' : (T : ℝ) ≤ 2 := by exact_mod_cast h
      have b : (T : ℝ) / Real.log (2 + T) ≤ 2 := (div_le_self T.coe_nonneg hl).trans h'
      have b' : ((T : ℝ) / Real.log (2 + T)) ^ (1 / 4 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow hr b (by norm_num)).trans
          (Real.rpow_le_self_of_one_le one_le_two (by norm_num))
      have m := mul_le_mul (min_le_right c₀ (1 / 2)) b' (Real.rpow_nonneg hr _) (by norm_num)
      linarith
  · have hi := (speed Ω P N hn).2.1 T 0
    obtain ⟨hY, hb⟩ := column Ω P N hn T hT 0 (by simpa using hU.le)
    have m := AnchorMoment.mad_column squareConversion hn hi hY
    have s := step_mean hK hk hn T hi fun x hx =>
      (tail Ω P N hn).2 T 0 x (by simpa using ha.le) hx
    have p : 1 ≤ (T : ℝ) ^ (1 / 2 - γ) := Real.one_le_rpow hT' (by linarith)
    have q : 0 < 1 + K / k := by positivity
    have e := mul_le_mul_of_nonneg_left p (show 0 ≤ 1 + 2 * (1 + K / k) by positivity)
    linarith

end TetrominoDeposition.Sh.Decay

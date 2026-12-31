/-
Le Chen. Eventual admissibility and existence of the least dyadic multiplier. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.AdmitSize
public import TetrominoDeposition.Ages.WideRiseSites
public import TetrominoDeposition.Ages.TailMomentRise
public import TetrominoDeposition.Ages.TailMomentShortfall
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u θ cap T a c C γ M : ℝ}

lemma admit_large (h : LineInput.{v}) (hk : X.KernelInput)
    (hs : X.ScoreBounds a c C) (hv : X.SpeedInput a γ M) (hu : |u| ≤ a)
    (hc : 0 < c) (hC : 0 < C) (hcap : 0 < cap) (hT : 1 ≤ T) (θ : ℝ) :
    ∀ᶠ K in atTop, X.Admissible u θ cap T K := by
  let U := max (shortfallConstant a c C M * (1+T)) (tailMomentConstant c 2 * (1+Real.sqrt T))
  let Q := 1+1/cap
  have hQ : 0 ≤ Q := by unfold Q; positivity
  filter_upwards [eventually_ge_atTop (largeBudget T Q U)] with K hK
  have hKT : T ≤ K := (le_max_left _ _).trans hK
  refine ⟨hT.trans hKT,fun r hr => ?_⟩
  have hr' := zero_lt_one.trans_le hr.1
  have hu' := hu.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨hi,hb⟩ := shortfall_moment hk hs hv hc hC hu hr'.le
  have hb' : (∫ ω, X.shortfall u r ω ∂X.law) ≤ U :=
    hb.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hr.2)
      (shortfallConstant_pos ((abs_nonneg u).trans hu) hC c M).le).trans (le_max_left _ _))
  obtain ⟨hj,hsq⟩ := score_rise_square_zero hs hc hu' hr'
  have hM := tailMomentConstant_pos c 2
  have he : tailMomentConstant c 2 * (1 + Real.sqrt r) ≤ U :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.sqrt_le_sqrt hr.2)) hM.le)
      (le_max_right _ _)
  obtain ⟨_,_,_,_,hw,hsize⟩ := local_scales (θ := θ) hs hv hu hcap (hT.trans hKT) hr
  obtain ⟨hf,hg⟩ := rise_sq_single h hw.le hj
    (hsq.trans (pow_le_pow_left₀ (by positivity) he 2))
  have hKD : K ≤ X.budget u θ T K r :=
    (le_mul_of_one_le_right (zero_le_one.trans (hT.trans hKT))
      (le_add_of_nonneg_right (X.fluct_nonneg r u))).trans
      (mul_le_budget hs hu (zero_le_one.trans (hT.trans hKT)) hr)
  exact ⟨hi,hf,(add_le_add hb' (Real.sqrt_le_sqrt hg)).trans
    (rise_allowance hT hr.2 hQ hw.le hsize (hK.trans hKD))⟩

end Diagram

end TetrominoDeposition.Ages

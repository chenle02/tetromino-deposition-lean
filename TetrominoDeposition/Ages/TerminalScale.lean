/-
Le Chen. The inactive cap and scales at the end of a horizon. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.HorizonRatio
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C u θ T γ M cap K : ℝ}

lemma cap_inactive (hs : X.ScoreBounds a c C) (hv : X.SpeedInput a γ M)
    (hu : |u| ≤ a) (hc : cap ∈ Ioo 0 a) (hθ : θ < 1/4) :
    ∀ᶠ T in atTop, X.slope u θ cap T < cap := by
  have hk := curvature_pos hv hu hc
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop ((1+C)/X.curvature u cap))]
    with T hT ht
  have hpos := zero_lt_one.trans_le hT
  have h₁ := (div_lt_iff₀ hk).mp ht
  have h₂ := mul_lt_mul_of_pos_left h₁ (Real.sqrt_pos.mpr hpos)
  rw [← mul_assoc,← sq,Real.sq_sqrt hpos.le,mul_comm (Real.sqrt T)] at h₂
  have h₃ := (cutoff_greatest hv hc.1 hpos (envelope_pos (θ := θ) hs hu hT) u).1
  change X.slope u θ cap T ∈ X.feasible u cap T (X.envelope u θ T) at h₃
  refine lt_of_le_of_ne h₃.1.2 fun he => ?_
  have h₄ := h₃.2
  rw [he] at h₄
  exact h₂.not_ge (h₄.trans (envelope_upper hs hu hT hθ))

lemma budget_terminal (X : Diagram Ω) (hT : 1 ≤ T) (u θ K : ℝ) :
    X.budget u θ T K T = K * X.envelope u θ T := by
  rw [budget,div_self (zero_lt_one.trans_le hT).ne',Real.one_rpow,mul_one]

lemma terminal_scale (hs : X.ScoreBounds a c C) (hv : X.SpeedInput a γ M)
    (hu : |u| ≤ a) (hc : 0 < cap) (hT : 1 ≤ T) (hK : 1 ≤ K)
    {L : ℝ} (hL : K ≤ L) :
    X.budget u θ T K T ∈ Icc (X.envelope u θ T) (L * X.envelope u θ T) ∧
    X.localSlope u θ cap T K T ∈ Icc (X.slope u θ cap T) (L * X.slope u θ cap T) ∧
    X.localWidth u θ cap T K T ∈ Icc (X.width u θ cap T) (L * X.width u θ cap T) := by
  have hp := zero_lt_one.trans_le hT
  have he := envelope_pos (θ := θ) hs hu hT
  have hd : X.envelope u θ T ≤ X.budget u θ T K T := by
    rw [budget_terminal X hT]
    exact le_mul_of_one_le_left he.le hK
  obtain ⟨h₁,h₂,h₃,h₄⟩ := width_allowance hv hc u hp he hd
  have hr : X.budget u θ T K T / X.envelope u θ T ≤ L := by
    rw [X.budget_terminal hT,mul_div_cancel_right₀ _ he.ne']
    exact hL
  have hh := cutoff_pos hv hc hp he u
  exact ⟨⟨hd,(div_le_iff₀ he).mp hr⟩,⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right hr hh.le)⟩,
    h₃,h₄.trans (mul_le_mul_of_nonneg_right hr (div_pos he hh).le)⟩

end Diagram

end TetrominoDeposition.Ages

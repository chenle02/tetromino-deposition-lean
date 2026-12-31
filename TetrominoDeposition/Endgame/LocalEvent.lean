/-
Le Chen. One event for the profile, the fixed penalty and both flat estimates. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Endgame.LocalProfileTail
public import TetrominoDeposition.Endgame.LocalGain
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}
  {t : ℕ} {s : Time} {y : ℤ} {c ε q p M A B K z m C : ℝ}

def Sized (D : LocalData Ω) (A : ℝ) (t : ℕ) : Prop :=
  1 ≤ D.B t ∧ D.B t ≤ t ∧ 1 ≤ D.B (2*t) ∧ D.B (2*t) ≤ A * D.B t

def Safe (D : LocalData Ω) (A : ℝ) (t : ℕ) (s : Time) (y : ℤ)
    (z : ℝ) (w : Ω × Profile ℝ) : Prop :=
  good (D.N w.1) ∧ linearProfile A (D.B t) z y w.2 ∧
    w.1 ∉ penaltyEvent D s y (D.B (2*t)) z ∧
    |height (D.N w.1) (D.A w.1) s y 0 - (s : ℝ) * D.v| ≤ z * D.B (2*t) ∧
    ¬ missed .start y (z * D.width (2*t)) (D.N w.1) (D.A w.1) s 0

lemma exp_price (hc : 0 < c) (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℝ, 1 ≤ z → Real.exp (-c*z) ≤ K*z^(-M) := by
  obtain ⟨R,hR⟩ := eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero M c hc).eventually
      (gt_mem_nhds zero_lt_one))
  let H := max R 1
  have hh : 1 ≤ H := le_max_right ..
  refine ⟨H^M,by positivity,?_⟩
  intro z hz
  rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  by_cases h : R ≤ z
  · exact (hR z h).le.trans (Real.one_le_rpow hh hM.le)
  · calc
      _ ≤ H^M * 1 := mul_le_mul
        (Real.rpow_le_rpow (by positivity) ((le_of_not_ge h).trans (le_max_left ..)) hM.le)
        (Real.exp_le_one_iff.mpr (by nlinarith)) (by positivity) (by positivity)
      _ = _ := mul_one _

end TetrominoDeposition.Endgame

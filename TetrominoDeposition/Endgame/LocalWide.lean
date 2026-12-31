/-
Le Chen. Fast decay of both the exit probability and the absolute moment. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalLossTail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}
  {t : ℕ} {s : Time} {y : ℤ} {c ε q p M A B K z m C : ℝ}

lemma wide_loss (h : MarkedClocks α P D.N D.A) (hA : 1 ≤ A) (hsafe : SafeCost P D μ A)
    (hc : 0 < c) (he : 0 < ε) (hq : 1 ≤ q) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
      ∀ s : Time, s ≤ 2 * (t : Time) → ∀ (y : ℤ) (m : ℝ),
      c * (t : ℝ) ^ ε ≤ m → ∀ k : Cut,
        (P.prod μ).real (D.exits k s y (m * D.width t)) ≤ C * (t : ℝ) ^ (-M) ∧
        Moment (P.prod μ) (D.loss k s y (m * D.width t)) q C ((t : ℝ) ^ (-M)) := by
  let p := 2*q
  have hq' := zero_lt_one.trans_le hq
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨C,hC,ht⟩ := crude_loss hA hsafe (by positivity : 0 < 2*p)
  obtain ⟨H,hH,hT⟩ := wide_exit hA hsafe hc he (by positivity : 0 < (M+1)*(2*p))
  obtain ⟨G,hG,hU⟩ := wide_exit hA hsafe hc he hM
  refine ⟨max G (2*(H+C+1)),by positivity,?_⟩
  filter_upwards [ht,hT,hU,eventually_gt_atTop 0] with t h₁ h₂ h₃ ht' s hs y m hm k
  have hr : 0 ≤ m * D.width t := mul_nonneg ((by positivity : 0 ≤ c*(t:ℝ)^ε).trans hm)
    (sq_nonneg _)
  refine ⟨(h₃ s hs y m hm k).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
    (by positivity)),?_⟩
  have hm' := loss_meas (μ := μ) h k s y hr
  have tail (u : ℝ) (hu : 1 ≤ u) :
      (P.prod μ).real {w | (t:ℝ)^(-M)*u < |D.loss k s y (m*D.width t) w|} ≤
        (H+C)*u^(-p) := by
    apply combine_prices (by positivity : 0 < (t:ℝ)) (by positivity : 0 < u)
      hC hH measureReal_nonneg (M := M)
    · exact (loss_cover h (by positivity) hr k).trans (h₂ s hs y m hm k)
    · exact h₁ s hs y _ hr k _ (by positivity)
  have hq'' := power_moment hm' hq' (add_pos hH hC) (by positivity : 0 < (t:ℝ)^(-M)) tail
  exact ⟨hq''.1,hq''.2.1,hq''.2.2.trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩

end TetrominoDeposition.Endgame

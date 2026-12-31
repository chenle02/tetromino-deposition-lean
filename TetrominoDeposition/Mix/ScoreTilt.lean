/-
Le Chen. Proof of `LowerScoresSupplyEvery`, fourth part: the tilt of
L:mix-n-f07. A value a above the mean and below (log Z)(Θ)/Θ is the mean under a tilt in
(0,Θ). The mean value theorem and the intermediate value theorem are enough. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ScoreMoment
public import Mathlib.Probability.Moments.Tilted

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)

/-- A tilt with a given mean. -/
theorem exists_tilt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Ω → ℝ} (hG : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * G ω)) μ) {a Θ : ℝ} (hΘ : 0 < Θ)
    (low : ∫ ω, G ω ∂μ < a) (high : a * Θ < cgf G μ Θ) :
    ∃ θ ∈ Ioo 0 Θ, ∫ ω, G ω ∂(μ.tilted fun ω => θ * G ω) = a := by
  have all (t : ℝ) : t ∈ interior (integrableExpSet G μ) := by
    rw [show integrableExpSet G μ = univ from eq_univ_of_forall hG, interior_univ]
    trivial
  have an (t : ℝ) : AnalyticAt ℝ (cgf G μ) t := analyticAt_cgf (all t)
  have dc : Continuous (deriv (cgf G μ)) :=
    continuous_iff_continuousAt.mpr fun t => (an t).deriv.continuousAt
  obtain ⟨ξ,hξ,e⟩ := exists_deriv_eq_slope (cgf G μ) hΘ
    (fun t _ => (an t).continuousAt.continuousWithinAt)
    fun t _ => (an t).differentiableAt.differentiableWithinAt
  have z : deriv (cgf G μ) 0 = ∫ ω, G ω ∂μ := by
    have := integral_tilted_mul_self (all 0)
    simpa using this.symm
  have big : a < deriv (cgf G μ) ξ := by
    rw [e, cgf_zero, sub_zero, sub_zero, lt_div_iff₀ hΘ]
    exact high
  obtain ⟨θ,hθ,h⟩ := intermediate_value_Ioo hξ.1.le dc.continuousOn
    (show a ∈ Ioo (deriv (cgf G μ) 0) (deriv (cgf G μ) ξ) from ⟨z ▸ low,big⟩)
  exact ⟨θ,⟨hθ.1,hθ.2.trans hξ.2⟩,(integral_tilted_mul_self (all θ)).trans h⟩

universe v

/-- All exponential moments of the score exist. -/
lemma score_exp {S : Type v} [MeasurableSpace S] (X : Diagram S) {p : ℝ} (hp : 0 ≤ p) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * X.score 0 p 0 0 ω)) X.law := by
  have mG := (X.score_integrable Speed.lineInput.{v} 0 p 0 0).aestronglyMeasurable
  refine (score_moments X hp (le_max_left 1 |t|)).1.mono'
    (Real.measurable_exp.comp_aemeasurable (mG.aemeasurable.const_mul t)).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

end TetrominoDeposition.Mix

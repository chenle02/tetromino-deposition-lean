/-
Le Chen. The estimate at every radius and the upper curvature bound. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureCancel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {α : unitInterval}
  {d : ℝ≥0}

lemma covariance_steps (hd : 0 < d) (hw : Gaussian.Walk ν d)
    (hc : MarkedClocks α P D.N D.A) (hs : Scales D) (hl : LocalBounds P D ν) :
    CovSteps P D ν := by
  intro M hM
  obtain ⟨A,hA,he⟩ := clip_error hc hs hl M hM
  obtain ⟨_,_,hb⟩ := hs
  have hf := fourth_pos d
  refine ⟨3 * (A + fourth d), by positivity, ?_⟩
  filter_upwards [hb,he] with t hB h r hr
  have hp := zero_lt_one.trans_le hB.1
  have hw' : 0 < D.width t := sq_pos_of_pos hp
  have hr' := hw'.trans_le hr
  have hr₂ : (0 : ℝ) < ((2*r : ℕ) : ℝ) := by push_cast; positivity
  have ha : 0 < D.B t * ((r : ℝ) / D.width t) ^ (-M) := by positivity
  rw [covariance_diff hd hw hc (by exact_mod_cast hr') (gain_L2 hl t) (h r hr).1]
  refine (abs_sub _ _).trans ((add_le_add (covariance_size hw ha (h r hr) hr₂)
    (covariance_size hw ha (h r hr) hr')).trans_eq ?_)
  push_cast
  ring

/-- The first and third clauses of CurvatureBounds, with the upper
half of the second. The same response and variance occur throughout. -/
theorem covariance_upper (hd : 0 < d) (hw : Gaussian.Walk ν d)
    (hc : MarkedClocks α P D.N D.A) (hs : Scales D) (hl : LocalBounds P D ν) :
    (∀ t : ℕ, (∀ᶠ p : ℝ in 𝓝 0, Integrable (D.tiltValue t p) (P.prod ν) ∧
      DifferentiableAt ℝ (D.slopeMean P ν t) p) ∧
      HasDerivAt (deriv (D.slopeMean P ν t)) (D.response P ν t) 0) ∧
    CovBound P D ν d ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, D.response P ν t ≤ C * D.B t ^ 3) := by
  have he := derivative_upper hd hw hc hs hl
  exact ⟨he.1, he.2.2 (covariance_steps hd hw hc hs hl)⟩

end TetrominoDeposition.Endgame.Curvature

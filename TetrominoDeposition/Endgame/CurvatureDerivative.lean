/-
Le Chen. The derivative, its covariance limit and the implication for the upper bound. Book,
Chapter 16.
For the second derivative of the expected height with respect to the initial slope, we follow
the draft KPZ scaling for ballistic deposition directed by James Stephens, which credits A
conditional mean test for the directed landscape, a manuscript of the
FPP-fluctuations project.
-/
module

public import TetrominoDeposition.Endgame.CurvatureLimit
public import TetrominoDeposition.Endgame.CurvatureSize

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

/-- First package of L:tt-curvature. The second package supplies CovSteps,
the uniform estimate for one doubling at all orders. -/
theorem derivative_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : LocalData Ω} {α : unitInterval}
    {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0}
    (hd : 0 < d) (hw : Gaussian.Walk ν d) (hc : MarkedClocks α P D.N D.A)
    (hs : Scales D) (hl : LocalBounds P D ν) :
    (∀ t : ℕ, (∀ᶠ p : ℝ in 𝓝 0, Integrable (D.tiltValue t p) (P.prod ν) ∧
      DifferentiableAt ℝ (D.slopeMean P ν t) p) ∧
      HasDerivAt (deriv (D.slopeMean P ν t)) (D.response P ν t) 0) ∧
    CovLimit P D ν d ∧
    (CovSteps P D ν → CovBound P D ν d ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, D.response P ν t ≤ C * D.B t ^ 3) := by
  have he := covariance_limit hc hw hd hl
  refine ⟨?_, he, ?_⟩
  · intro t
    obtain ⟨N, h⟩ := exists_cover hc t
    have h' := h.mean_deriv hc hw hd hl
    exact ⟨h'.1, h'.2.1⟩
  · intro h
    have hc' := covariance_bound hs he h
    exact ⟨hc', response_upper hd hs hc' (gainCov_size hw hs hl)⟩

end TetrominoDeposition.Endgame.Curvature

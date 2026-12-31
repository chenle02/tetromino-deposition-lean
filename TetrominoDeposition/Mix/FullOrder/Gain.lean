/-
Le Chen. Unit B of milestone 4: the speed gain (Clause 3) at fraction zero. The speeds
converge at every slope. Book, Chapter 1.
-/
module

public import TetrominoDeposition.Mix.FullOrderTarget
import TetrominoDeposition.Mix.FractionZero

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

universe u

/-- **Clause 3 at fraction zero**, with the constants of the positive fractions. -/
theorem speedGainZero (c C h₀ : ℝ) : SpeedGainZero.{u} c C h₀ := by
  intro L k
  obtain ⟨α, -, -, -, -, -, ha, hα, -⟩ := FractionZero.scores_near.{u}
  obtain ⟨g, hg, -⟩ := L.2
  choose f hf b using fun n => k (α n) (ha n)
  have t (v : ℝ) := FractionZero.speed_limit L hα hf (hg 0) v
  exact ⟨g 0, hg 0, fun v hv => ⟨ge_of_tendsto' ((t v).sub (t 0)) fun n => (b n v hv).1,
    le_of_tendsto' ((t v).sub (t 0)) fun n => (b n v hv).2⟩⟩

end TetrominoDeposition.Mix

/-
Le Chen. Unit B of milestone 4: the variance (Clause 2) at fraction zero. The first two
moments converge. Book, Chapter 1.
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

/-- **Clause 2 at fraction zero**, with the constants of the positive fractions. -/
theorem varianceZero (c C : ℝ) : VarianceZero.{u} c C := by
  intro L k S _ P _ G hG s
  obtain ⟨α, S', _, P', _, G', ha, hα, h⟩ := FractionZero.scores_near.{u}
  have l₁ := FractionZero.score_limit L hα h hG s (F := fun x => x) continuous_id
    ⟨1, 1, fun x => by linarith⟩
  have l₂ := FractionZero.score_limit L hα h hG s (F := fun x => x ^ 2) (by fun_prop)
    ⟨1, 2, fun x => by rw [abs_pow, one_mul]; gcongr; linarith⟩
  have m : MemLp (fun ω => G ω s) 2 P := (memLp_two_iff_integrable_sq
    (FractionZero.score_measurable hG s).aestronglyMeasurable).2 l₂.2.1
  have t : Tendsto (fun n => variance (fun ω => G' n ω s) (P' n)) atTop
      (𝓝 (variance (fun ω => G ω s) P)) := by
    rw [variance_eq_sub m]
    refine (l₂.2.2.sub (l₁.2.2.pow 2)).congr fun n => ?_
    exact (variance_eq_sub (k (α n) (ha n) _ _ _ (h n) s).1).symm
  exact ⟨m, ge_of_tendsto' t fun n => (k (α n) (ha n) _ _ _ (h n) s).2.1,
    le_of_tendsto' t fun n => (k (α n) (ha n) _ _ _ (h n) s).2.2⟩

end TetrominoDeposition.Mix

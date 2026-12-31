/-
Le Chen. Unit B of milestone 4: the deficit of the mean and the mean deviation (Clause 5) at
fraction zero. The centre of the deviation moves with the fraction, and it converges. Book,
Chapter 1.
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

/-- The mean deviation changes by at most the change of the centre. -/
lemma deviation_center {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {X : S → ℝ} (hX : Integrable X P) (a b : ℝ) :
    |∫ ω, |X ω - a| ∂P - ∫ ω, |X ω - b| ∂P| ≤ |a - b| := by
  have i (x : ℝ) : Integrable (fun ω => |X ω - x|) P := (hX.sub (integrable_const x)).abs
  rw [← integral_sub (i a) (i b)]
  have h := norm_integral_le_of_norm_le_const (μ := P) (C := |a - b|)
    (f := fun ω => |X ω - a| - |X ω - b|) (.of_forall fun ω => by
      have := abs_abs_sub_abs_le_abs_sub (X ω - a) (X ω - b)
      rwa [sub_sub_sub_cancel_left, abs_sub_comm b a] at this)
  simpa using h

/-- **Clause 5 at fraction zero**, with the constants of the positive fractions. -/
theorem deficitZero (c C s₀ : ℝ) : DeficitZero.{u} c C s₀ := by
  intro L k
  obtain ⟨α, S', _, P', _, G', ha, hα, h⟩ := FractionZero.scores_near.{u}
  obtain ⟨g, hg, -⟩ := L.2
  choose f hf b using fun n => k (α n) (ha n)
  refine ⟨g 0, hg 0, fun S _ P _ G hG s hs => ?_⟩
  have l₁ := FractionZero.score_limit L hα h hG s (F := fun x => x) continuous_id
    ⟨1, 1, fun x => by linarith⟩
  have l₂ := FractionZero.score_limit L hα h hG s (F := fun x => |x - ∫ ω, G ω s ∂P|)
    (by fun_prop) ⟨1 + |∫ ω, G ω s ∂P|, 1, fun x => by
      rw [abs_abs, pow_one]
      nlinarith [abs_sub x (∫ ω, G ω s ∂P), abs_nonneg x, abs_nonneg (∫ ω, G ω s ∂P)]⟩
  have d := ((FractionZero.speed_limit L hα hf (hg 0) 0).const_mul (s : ℝ)).sub l₁.2.2
  have z : Tendsto (fun n => |(∫ ω, G' n ω s ∂P' n) - ∫ ω, G ω s ∂P|) atTop (𝓝 0) := by
    simpa using (l₁.2.2.sub_const (∫ ω, G ω s ∂P)).abs
  have e : Tendsto (fun n => ∫ ω, |G' n ω s - ∫ ω, G' n ω s ∂P' n| ∂P' n) atTop
      (𝓝 (∫ ω, |G ω s - ∫ ω, G ω s ∂P| ∂P)) := by
    have q := (squeeze_zero_norm (fun n => deviation_center (l₁.1 n) _ _) z).add l₂.2.2
    simpa using q
  have r (n : ℕ) := b n (S' n) (P' n) (G' n) (h n) s hs
  exact ⟨⟨ge_of_tendsto' d fun n => (r n).1.1, le_of_tendsto' d fun n => (r n).1.2⟩,
    ge_of_tendsto' e fun n => (r n).2.1, le_of_tendsto' e fun n => (r n).2.2⟩

end TetrominoDeposition.Mix

/-
Le Chen. The centred exponential moment in sticky units. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreSupplyClock

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages.ScoreSupply

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {p s t a u D z : ℝ}

lemma scale_le_one (X : Diagram Ω) : X.d ≤ 1 :=
  Real.sqrt_le_one.mpr X.α.property.2

lemma moment_gen (X : Diagram Ω) (hu : |u / X.d| ≤ D) (hp : 0 ≤ p)
    (θ : ℝ) (hθ : |θ| ≤ 1 / (2 * gainBound X.α D)) :
    let Y := fun ω => X.score 0 p u 0 ω - X.mean p u
    Integrable (fun ω => Real.exp (θ * Y ω)) X.law ∧
    (∫ ω, Real.exp (θ * Y ω) ∂X.law) ≤ Real.exp (gainBound X.α D ^ 2 * θ^2 * p) := by
  intro Y
  have hd := X.d_pos
  have ht : |θ * X.d| ≤ 1 / (2 * gainBound X.α D) := by
    rw [abs_mul, abs_of_pos hd]
    exact (mul_le_of_le_one_right (abs_nonneg θ) (scale_le_one X)).trans hθ
  have he := ((scoreConcentration X.α X.pos D ((abs_nonneg _).trans hu) Ω X.law
    X.N X.B X.clocks (u / X.d) hu 0 (X.physical p)).1 (θ * X.d) ht).2.2
  have hy (ω : Ω) : θ * Y ω = θ * X.d * (raw X p u ω - avg X p u) := by
    rw [show Y ω = _ from centered X p u ω, mul_assoc]
  have hpow : gainBound X.α D ^ 2 * θ^2 * p =
      gainBound X.α D ^ 2 * (θ * X.d)^2 * (X.physical p : ℝ) := by
    rw [clock X hp, mul_pow]
    field_simp
  simp only [hy, hpow]
  exact he

end TetrominoDeposition.Ages.ScoreSupply

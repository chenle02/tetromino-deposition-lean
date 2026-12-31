module
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Independence.Basic
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetrominoDeposition.Speed

/-- Independent B₁, …, B_k with a common exponential moment bound at λ₀ and
means at most −c: there are λ′, c′ > 0 depending on c, λ₀, K only with
P(Σ B_i ≥ −x) ≤ exp(λ′ x − c′ k) for every x ≥ 0. -/
def NegativeDriftSum.{v} : Prop :=
  ∀ c lam₀ K : ℝ, 0 < c → 0 < lam₀ → ∃ lam c' : ℝ, 0 < lam ∧ 0 < c' ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (k : ℕ) (B : Fin k → Ω → ℝ), (∀ i, Measurable (B i)) → iIndepFun B P →
      (∀ i, Integrable (fun ω => Real.exp (lam₀ * |B i ω|)) P ∧
        ∫ ω, Real.exp (lam₀ * |B i ω|) ∂P ≤ K) →
      (∀ i, ∫ ω, B i ω ∂P ≤ -c) →
      ∀ x : ℝ, 0 ≤ x →
        P.real {ω | -x ≤ ∑ i, B i ω} ≤ Real.exp (lam * x - c' * k)

end TetrominoDeposition.Speed

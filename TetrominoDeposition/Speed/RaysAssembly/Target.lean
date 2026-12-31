/-
Le Chen. Finite endpoints and the last probability bound for affine rays. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.StrictNearZeroTarget
public import TetrominoDeposition.Speed.ProfileDynamics
public import TetrominoDeposition.Speed.ListCountTarget
public import TetrominoDeposition.Speed.NegativeDriftSumTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Finset

namespace TetrominoDeposition.Speed

/-- A failed ray has a maximal affine interval with two finite endpoints. Both endpoints qualify
for the stationary laws. -/
def FiniteEndpoints : Prop :=
  ∀ g : ℝ → ℝ, Continuous g → ¬ AffineRays g →
    ∃ a b m c : ℝ, a < b ∧ (∀ x ∈ Icc a b, g x = m * x + c) ∧
      NotInteriorAffine g a ∧ NotInteriorAffine g b

/-- An upper bound uniform in the number of slabs and their duration.
B i j is the normalized maximum in slab i at centre index j. Independence
is required only along each deterministic list, never across lists. -/
def ListBarrier.{v} : Prop :=
  ∀ ρ C c lam₀ K : ℝ, 0 < ρ → 0 < C → 0 < c → 0 < lam₀ →
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : Fin k → ℤ → Ω → ℝ),
      (∀ i j, Measurable (B i j)) →
      (∀ l : Fin k → ℤ, iIndepFun (fun i => B i (l i)) P) →
      (∀ i j, Integrable (fun ω => Real.exp (lam₀ * |B i j ω|)) P ∧
        (∫ ω, Real.exp (lam₀ * |B i j ω|) ∂P) ≤ K) →
      (∀ i j, (∫ ω, B i j ω ∂P) ≤ -c) →
      let V := C * (k : ℝ)^((3 : ℝ)/4)
      P.real {ω | ∃ z : ℕ → ℝ, z 0 = 0 ∧
        (∑ i ∈ range (k - 1), |z (i + 1) - z i|) ≤ V ∧
        -V ≤ ∑ i : Fin k, B i (follow ρ z i) ω} < 1/4

end TetrominoDeposition.Speed

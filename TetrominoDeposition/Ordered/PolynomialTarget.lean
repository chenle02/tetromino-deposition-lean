/-
Le Chen. Conditional polynomial exchange, Book, Chapter 16.
-/
module

public import TetrominoDeposition.Ordered.DeterminantTarget
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {n L H d ε η c M S D R C q θ γ : ℝ} {m b J : ℕ}

/-- Checks at the choice of parameters in P:tt-weights. Here e denotes
the exponent η of the list conditions, a and b the exponents a_* and b_*.
The early bound is invoked at equality. -/
def WeightParameters : Prop :=
  ∀ a b c₁ : ℝ, 0 < a → 2*b < 1 → 0 < c₁ →
    let e := min a (1-2*b)
    let r := min (1/4) (c₁/3)
    let g := e*r/16
    0 < e ∧ 0 < r ∧ r ≤ 1/4 ∧ r < min (1/2) (2*c₁/3) ∧
    0 < g ∧ g = e * min (r/16) (r/8) ∧ g ≤ e/64 ∧ g + 2*b < 1 ∧
    g = e * (r/8) / 2 ∧ g ≤ e*r/8 ∧ -c₁ + r + r/2 ≤ -c₁/2 ∧
    0 < 1-r/2 ∧ 1-r/2 < 1-r/4 ∧ 1-r/4 < 6 ∧
    ∀ n : ℝ, 1 ≤ n → n ≤ n ^ (1+r) ∧ n ^ (1+r) ≤ n ^ (5/4 : ℝ)

/-- Sufficient one-scale estimates. Constants have been absorbed by
slightly reducing the exponents. η here is the shell frequency error. -/
structure ScaleBounds (n L H d γ : ℝ) (m b : ℕ) (η c M S D R : ℝ) : Prop where
  base : 1 ≤ n
  blocks : 10*b ≤ m
  radii_lo : L * Real.log n ≤ m
  radii_hi : (m : ℝ) ≤ H * Real.log n
  shell : η ≤ n ^ (-19 : ℝ)
  volume : c ≤ n ^ (6 : ℕ)
  envelope : M ≤ n
  total : S ≤ n ^ γ
  discarded : D ≤ n ^ (-d)
  restored : R ≤ n ^ (-d)

/-- Conditional uniform polynomial exchange for every instance of the
finite interfaces obeying the scale bounds. Choose ε before the random
changes, θ after C, q, b and d, then the total mass exponent γ. -/
def ConditionalPolynomial.{u,v,s,t} : Prop :=
  WeightParameters ∧
  ∀ L H : ℝ, 0 < L → 0 < H →
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
  ∀ (b : ℕ) (C q d : ℝ), 0 < b → 0 < C → 0 < q → 0 < d → d ≤ 1 →
  ∃ θ : ℝ, 1 < θ ∧ (θ-1)*(C/q) ≤ 1/2 ∧
  ∃ γ : ℝ, 0 < γ ∧
  ∀ (n : ℝ) (m : ℕ) (η c M S D R : ℝ),
    0 ≤ η → 0 ≤ c → 0 ≤ M → 0 ≤ S → 0 ≤ D →
    ScaleBounds n L H d γ m b η c M S D R →
    θ ^ (m / (2*b)) ≤ n ^ (d/4) ∧
    ∀ (O : Type u) (X : Type v) (F : Type s) (A : Type t)
      [MeasurableSpace O] [MeasurableSpace X] [MeasurableSpace F] [MeasurableSpace A]
      (τ : Measure O) (Q : Measure X) (ν : Measure F) (ρ : Measure A)
      [IsProbabilityMeasure τ] [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
      [IsProbabilityMeasure ρ] (l r : Experiment (O × X)) (T : Tests (Joint O X) m)
      (rad : Fin m → Radius (Joint O X) F) (a : Fin m → Attempt (Joint O X) A),
      l.Bounds (τ.prod Q) c M S D R → r.Bounds (τ.prod Q) c M S D R →
      (∀ z, (rearrange z).1 ∉ l.bad → (rearrange z).2 ∉ r.bad →
        0 < mass (paired l r) z → z ∈ T.V) →
      FrequencyLaws (τ.prod τ) (Q.prod Q) T ε η →
      RadiusLaws (jointLaw τ Q) ν ρ (paired l r) T b C q rad a →
      let P := τ.prod Q
      |l.bulkX P c * r.bulkY P c - l.bulkY P c * r.bulkX P c| ≤ 18 * n ^ (-γ) ∧
      |l.fullX * r.fullY - l.fullY * r.fullX| ≤ 18 * n ^ (-γ)

end TetrominoDeposition.Ordered

/- Le Chen. T:no-spatial-limit, independent limits and a spatial obstruction. Book, Chapters 1 and
12. The first conclusion is the spatial obstruction, the second the joint limit. The model is
MarkedClocks (Statement.lean) and Mix.LineHeights at slope zero (Mix/OrderTarget.lean). Space is
the integer line and time is physical.

An instance of both regimes is τ = 1, T n = n + 1, α n = 1 / (n + 1)². Then α n * T n = 1 / (n
+ 1) ≤ 1 tends to zero. At each n take the inputs from (Mix.modelsExist (α n)).1 and the
zero-slope heights from its clause .2.2.1 (Mix/Models.lean). Take c n = n + 1, h n = 1 /
(n + 1) and the distinct sites j ↦ n + j. For example, the step extension at r reads the
scaled height at floor (r / h n), so both matching errors vanish. The constant zero field is
one candidate for the continuous limit.
-/
module

public import TetrominoDeposition.Mix.OrderTarget
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

universe u v

/-- **T:no-spatial-limit.** Along any positive null sequence of sticky fractions,
the sample spaces and marked clocks may vary. Fields carry the Borel σ-algebra
of uniform convergence on every compact subset of ℝ. The fields before the limit
can be discontinuous. It suffices to match the two sites 0 and 1 at mesh points
0 and h n up to errors vanishing in probability. Exact extensions of the whole
mesh are included. The centring is deterministic and common to both sites.

When α n * T n tends to zero, the centring is the observation time. For every
fixed k, the deterministic site injection may change with n. The limiting
product has mean zero and variance τ in each coordinate. For k = 0 it is a
law on the singleton of empty vectors. As T tends to infinity, it is eventually
positive and any earlier zero times have no effect on either conclusion. -/
def NoSpatialLimit : Prop :=
  ∀ (α : ℕ → unitInterval) (T : ℕ → ℝ≥0) (τ : ℝ≥0),
    (∀ n, 0 < (α n : ℝ)) → Tendsto (fun n => (α n : ℝ)) atTop (𝓝 0) →
    Tendsto T atTop atTop → (∃ A : ℝ, ∀ n, (α n : ℝ) * (T n : ℝ) ≤ A) → 0 < τ →
    ∀ (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)]
      (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
      (N : (n : ℕ) → Ω n → ℤ → ℝ≥0 → ℕ) (B : (n : ℕ) → Ω n → ℤ × ℕ → Bool)
      (H : (n : ℕ) → Ω n → ℤ → ℝ≥0 → ℝ),
      (∀ n, MarkedClocks (α n) (P n) (N n) (B n)) →
      (∀ n, LineHeights (P n) (N n) (B n) 0 (H n)) →
      let Y := fun (n : ℕ) (ω : Ω n) (i : ℤ) (c : ℝ) =>
        (H n ω i (T n * τ) - c) / Real.sqrt (T n : ℝ)
      (∀ (c h : ℕ → ℝ), (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
        let K := {s : Set ℝ | IsCompact s}
        letI : MeasurableSpace (UniformOnFun ℝ ℝ K) := borel _
        letI : BorelSpace (UniformOnFun ℝ ℝ K) := ⟨rfl⟩
        ∀ (X : (n : ℕ) → Ω n → UniformOnFun ℝ ℝ K),
          (∀ ε : ℝ, 0 < ε → Tendsto (fun n => (P n).real {ω |
            ε < |UniformOnFun.toFun K (X n ω) 0 - Y n ω 0 (c n)| ∨
            ε < |UniformOnFun.toFun K (X n ω) (h n) - Y n ω 1 (c n)|}) atTop (𝓝 0)) →
          ∀ (S : Type v) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
            (Z : S → UniformOnFun ℝ ℝ K),
            (∀ᵐ z ∂Q, ContinuousAt (UniformOnFun.toFun K (Z z)) 0) →
            ¬ TendstoInDistribution X atTop Z P Q) ∧
      (Tendsto (fun n => (α n : ℝ) * (T n : ℝ)) atTop (𝓝 0) →
        ∀ (k : ℕ) (i : ℕ → (Fin k ↪ ℤ)),
          TendstoInDistribution (fun n ω (j : Fin k) => Y n ω (i n j) (↑(T n * τ) : ℝ))
            atTop id P (Measure.pi fun _ : Fin k => gaussianReal 0 τ))

end TetrominoDeposition.Mix

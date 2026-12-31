/-
Le Chen. T:goe-flat, statement only. The candidate preserves Brownian increments of
rate D at each positive duration. Book, Chapter 18, E:goe-stationary-2.
-/
module

public import TetrominoDeposition.Goe.CompactTarget
public import TetrominoDeposition.Goe.ReferenceTarget
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Goe

/-- On the square of radius R every lattice reward from time zero to h exists and its
scaled value differs from I by at most ε. A missing entry fails the first conjunct. -/
def SliceApproximation (X : Cell.AxisZ) (c n h R ε : ℝ)
    (I : C(Icc (-R) R × Icc (-R) R, ℝ)) : Prop :=
  ∀ i j : ℤ, ∀ hi : i / n ^ (2 / 3 : ℝ) ∈ Icc (-R) R,
    ∀ hj : j / n ^ (2 / 3 : ℝ) ∈ Icc (-R) R,
      IsGreatest (cutRewards X (n * 0) (n * h) i j) (cutReward X (n * 0) (n * h) i j) ∧
        |rescaledReward X c n 0 h i j - I (⟨_, hi⟩, ⟨_, hj⟩)| ≤ ε

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω]

/-- The two compact convergence hypotheses at one duration. On each square the interpolants
live on the clock space, converge in law in the uniform topology and approximate the actual
lattice data in probability. The limit is the indicated slice of the same field K. -/
def StationarySliceLimit (μ : Measure T) [IsProbabilityMeasure μ]
    (N : T → ℤ → ℝ≥0 → ℕ) (A : T → ℤ × ℕ → Bool) (c : ℝ) (n : ℕ → ℝ) (h : ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → Field) : Prop :=
  ∀ R : ℝ, 1 ≤ R →
    ∃ (I : ℕ → T × T → C(Icc (-R) R × Icc (-R) R, ℝ))
      (L : Ω → C(Icc (-R) R × Icc (-R) R, ℝ)),
      (∀ ω x y, L ω (x, y) = step h (K ω) x y) ∧
      TendstoInDistribution I atTop L (fun _ => μ.prod μ) P ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun m => (μ.prod μ) {w |
        ¬ SliceApproximation (wholeAxis N A w) c (n m) h R ε (I m w)}) atTop (𝓝 0)

/-- The output strip of U1 at the single duration h, in the original spatial and height
units. The constants here may depend on h. -/
def StationarySliceStrip (P : Measure Ω) (K : Ω → Field) (h : ℝ) : Prop :=
  ∃ (c C : ℝ) (k : ℕ), 0 < c ∧ 0 < C ∧ ∀ a u : ℝ, 1 ≤ u →
    P {ω | ¬ ∀ y ∈ Icc a (a + h ^ (2 / 3 : ℝ)), ∀ x : ℝ,
        -(C * ((y - x) ^ 2 / h)) - C * h ^ (1 / 3 : ℝ) * u ^ k ≤ step h (K ω) x y ∧
          step h (K ω) x y ≤ -(c * ((y - x) ^ 2 / h)) + C * h ^ (1 / 3 : ℝ) * u ^ k}
      ≤ ENNReal.ofReal (C * Real.exp (-u))

/-- **L:goe-stationary, E:goe-stationary-2.** For each h > 0, with an independent Brownian
input of the model's rate D, the maximum is attained at every output and the output path
is continuous almost surely. After pinning at zero it has the law of the input. -/
def StationaryBTarget : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ (v : ℝ → ℝ) (D : ℝ≥0),
    Mix.PhysicalSpeed.{0} α v → StepVarianceAt.{0} α D → 0 < D →
    ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
      (N : T → ℤ → ℝ≥0 → ℕ) (A : T → ℤ × ℕ → Bool), MarkedClocks α μ N A →
    ∀ n : ℕ → ℝ, (∀ m, 0 < n m) → Tendsto n atTop atTop →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → Field),
    ∀ h : ℝ, 0 < h →
      StationarySliceLimit μ N A (v 0) n h P K → StationarySliceStrip P K h →
    ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
      (B : S → ℝ → ℝ), LineBrownian Q D B →
      (∀ᵐ p ∂P.prod Q, Continuous (forward (step h (K p.1)) (B p.2)) ∧
        ∀ y : ℝ, IsGreatest (range fun x => B p.2 x + K p.1 0 x h y)
          (forward (step h (K p.1)) (B p.2) y)) ∧
      IdentDistrib (fun (p : Ω × S) y => forward (step h (K p.1)) (B p.2) y -
        forward (step h (K p.1)) (B p.2) 0) B (P.prod Q) Q

end TetrominoDeposition.Goe

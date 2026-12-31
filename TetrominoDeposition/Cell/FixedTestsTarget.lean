/-
Le Chen. The three tests at the first allowance D = B + sup ‖H_s(0) − s v‖₂. Book, Chapter 15
(proof of L:fixed-penalty, "A first allowance"). First part of FixedTests, which
supplies `Cell.FixedTests α B` (FixedTailsTarget.lean).
-/
module

public import TetrominoDeposition.Cell.FixedTailsTarget
public import TetrominoDeposition.Cell.ShortfallSupplyTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables

universe u

/-- Second moments of the flat score at zero slope, centered at s·v(0) (not at the mean), bounded
on compact sets of ages (L:power-score, Chapter 14; the bias term is of order √((1+s)
log(2+s)), so the bound is linear). Named input: it makes the first allowance finite. The
constant precedes the space. -/
def CenteredScores (α : unitInterval) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      let v := velocity P N (marks ∘ M)
      ∀ s : Time,
        MemLp (fun ω => scoreFromZero N (marks ∘ M) .output 0 0 s ω - (s:ℝ) * v 0) 2 P ∧
        (eLpNorm (fun ω => scoreFromZero N (marks ∘ M) .output 0 0 s ω - (s:ℝ) * v 0) 2 P).toReal
          ≤ C * (1 + s)

/-- The first allowance D(t) = B(t) + sup over ages s ≤ t of the second norm of the centered flat
score at zero (Chapter 15). -/
def firstAllowance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Counts) (M : Ω → Bits) (v : ℝ) (B : ℝ → ℝ) (t : Time) : ℝ :=
  B t + ⨆ s : Set.Iic t,
    (eLpNorm (fun ω => scoreFromZero N (marks ∘ M) .output 0 0 s ω - (s:ℝ) * v) 2 P).toReal

/-- First part of FixedTests. With the inverse relation t κ(1/B(t)) = B(t) and
B → ∞, the three tests hold at slope 1/B with allowance K = M·D(t), M ≥ 2
chosen from η before the space. D(t) depends on the space; the comparison
D ≤ C·B is the second part. Not assumed: the fixed comparison, the late
ratios, any B-scale tail. -/
def FixedTestsFirst : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → FlatSpatialMoments.{u} α → CenteredScores.{u} α →
  ∀ v B : ℝ → ℝ,
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      velocity P N (marks ∘ M) = v) →
    (∀ t : ℝ, 0 < t → 0 < B t) → (∀ t : ℝ, 0 < t → t * kappa v (1 / B t) = B t) →
    Filter.Tendsto B Filter.atTop Filter.atTop →
    ∀ η : ℝ, 0 < η → ∃ M₀ t₀ : ℝ, 2 ≤ M₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
        let d := Real.sqrt (α:ℝ)
        ∀ t : Time, t₀ ≤ (t:ℝ) →
          let D := firstAllowance P N M (v 0) B t
          1 ≤ (α:ℝ)*t ∧ 0 < B t ∧ d*(1/B t) ≤ 1 ∧ B t ≤ D ∧ 1 ≤ d*(M₀*D) ∧
          directionTests P N M (v 0) t η (1/B t) (M₀*D)

end TetrominoDeposition.Cell

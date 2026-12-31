/-
Le Chen. Statements only: the variance through the start of the run.
Book, Chapter 12 (L:exit-band), the two-sided bound of E:exit-band. The exit times and the
uniform limit of R_α are left out.
-/
module

public import TetrominoDeposition.Mix.CentredNoise

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)

/-- E:exit-band in physical time, for the heights from the zero profile. At fraction zero the
variance is exactly t. -/
def ExitBand.{w} : Prop :=
  ∀ (α : unitInterval) (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℤ → ℝ≥0 → ℕ) (B : Ω → ℤ × ℕ → Bool), MarkedClocks α P N B →
    ∀ H, FlatSolution P N B H → ∀ t : ℝ≥0,
      let X := fun ω => (H ω 0 t : ℝ)
      MemLp X 2 P ∧ ((α : ℝ) = 0 → variance X P = t) ∧
      (0 < (α : ℝ) → (1 - Real.exp (-(α * t))) / α ≤ variance X P ∧
        variance X P ≤ (Real.exp (2 * (α * t)) - 1) / (2 * α))

/-- The same bound on the sticky clock for a general noise, at every site. The variance rate
1 - r² of the noise and the reward r of a stay together give rate one. The case r = 0 with
Brownian noise is fraction zero. -/
def StickyBand.{w} : Prop :=
  ∀ (r : ℝ), 0 ≤ r → r ≤ 1 →
  ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (W : Ω → Noise), CentredNoise (1 - r ^ 2) P N W →
    ∀ H : Ω → ℤ → Time → ℝ, (∀ᵐ ω ∂P, NoisePath r (N ω) (W ω) (fun _ => 0) (H ω)) →
      ∀ (i : ℤ) (s : Time),
        let X := fun ω => H ω i s
        MemLp X 2 P ∧ 1 - Real.exp (-(s : ℝ)) ≤ variance X P ∧
          variance X P ≤ (Real.exp (2 * s) - 1) / 2

end TetrominoDeposition.Mix

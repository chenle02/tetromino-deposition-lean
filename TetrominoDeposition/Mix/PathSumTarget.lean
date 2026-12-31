/-
Le Chen. Statement only: the number of paths between two ages and their
exponential sum. Book, Chapter 19 (L:mix-a3, E:mix-4), with the counts E:sticky-depth of
L:sticky-paths in Chapter 4.
-/
module

public import TetrominoDeposition.Mix.CentredNoise
public import TetrominoDeposition.Mix.NoiseTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)

/-- The weight in E:mix-4 of a path with its steps, its site x at the cut and its reward Q:
exp(z (k + |Q + u (x - y)|)), where k is the number of steps and y the output. -/
def pathWeight (y : ℤ) (u z : ℝ) (p : List ℤ × ℤ × ℝ) : ℝ :=
  Real.exp (z * (p.1.length + |p.2.2 + u * ((p.2.1 : ℝ) - y)|))

/-- L:mix-a3. The paths run from the output y at age t down to the cut a, with reward r for a
stay, and T is the length of the interval. The first two clauses are E:sticky-depth, the last
is E:mix-4. No constant depends on the fraction. -/
def PathSum.{w} : Prop :=
  ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (v r : ℝ) (N : Ω → Counts) (W : Ω → Noise), CentredNoise v P N W → 0 ≤ r → r ≤ 1 →
    ∀ (a t : Time), a ≤ t → ∀ y : ℤ,
    let T := (t : ℝ) - a
    let R := fun ω => noiseRoutes r (N ω) (W ω) a t y
    (∀ᵐ ω ∂P, (R ω).Finite) ∧
    (∀ k : ℕ,
      let C := fun ω => ({p ∈ R ω | p.1.length = k}.ncard : ℝ)
      Integrable C P ∧ (∫ ω, C ω ∂P) = Real.exp (-T) * (3 * T) ^ k / k.factorial ∧
      P.real {ω | ∃ p ∈ R ω, k ≤ p.1.length} ≤ (3 * T) ^ k / k.factorial) ∧
    ∀ U u z : ℝ, 0 ≤ U → |u| ≤ U → 0 < z →
      let S := fun ω => ∑' p : R ω, ENNReal.ofReal (pathWeight y u z p)
      AEMeasurable S P ∧ (∫⁻ ω, S ω ∂P) ≤ ENNReal.ofReal
        (2 * Real.exp (T * (3 * Real.exp ((2 + U) * z) - 1 + z ^ 2 * Real.exp z / 2)))

end TetrominoDeposition.Mix

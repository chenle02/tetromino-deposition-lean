/-
Le Chen. Stationary squares close to a list with distant independence. Book, Chapter 16
(P:tt-gaussian, averages of squares).
-/
module

public import TetrominoDeposition.Cell.BlockCompareTarget
public import TetrominoDeposition.Cell.FixedTailsTarget
public import TetrominoDeposition.Cell.PhysicalScaleTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Cell

open Graphical

universe u

/-- The list Z has the joint law under σ of all normalized increments over
adjacent blocks of length l after x. The list Y is close to it in the second norm
of squares, has bounded fourth moments, and two of its entries are independent
once their indices differ by more than 3 + √m/4. The constants depend on the
power K, and not on m, l or x. -/
def SquareBlocks (σ : Measure (Profile ℝ)) : Prop :=
  ∀ K : ℕ, ∃ (C : ℝ) (m₀ : ℕ), 0 < C ∧ 1 ≤ m₀ ∧
    ∀ m : ℕ, m₀ ≤ m → ∀ l : ℕ, 1 ≤ l → l ≤ m ^ K → ∀ x : ℤ,
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
        (Z Y : ℕ → Ω → ℝ),
        HasLaw (fun ω j => Z j ω) (σ.map fun X j => Gaussian.increment l x j X) Q ∧
        (∀ j, AEMeasurable (Y j) Q) ∧
        (∀ j, MemLp (fun ω => Z j ω ^ 2 - Y j ω ^ 2) 2 Q ∧
          (∫ ω, (Z j ω ^ 2 - Y j ω ^ 2) ^ 2 ∂Q) ≤ C * (m:ℝ) ^ (-(1:ℝ)/28)) ∧
        (∀ j, Integrable (fun ω => Y j ω ^ 4) Q ∧ (∫ ω, Y j ω ^ 4 ∂Q) ≤ C) ∧
        ∀ i j : ℕ, 3 + Real.sqrt m / 4 < |(i:ℝ) - j| → IndepFun (Y i) (Y j) Q

/-- Conditional on the comparison with flat blocks, the fixed tail bounds, the
elementary properties of B and a lower power of its growth. -/
def SquareBlocksSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (v B : ℝ → ℝ) (σ : Measure (Profile ℝ)),
    PhysicalScaleProps v B →
    (∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ ∀ t, t₀ ≤ t → c * t ^ a ≤ B t) →
    FixedTailBounds.{u} α v B → StationaryRoughness.{u} α (v 0) σ →
    FlatSpatialMoments.{u} α → BlockCompare.{u} α B σ → SquareBlocks.{u} σ

end TetrominoDeposition.Cell

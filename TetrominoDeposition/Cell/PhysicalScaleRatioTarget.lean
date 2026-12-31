/-
Le Chen. Lower power ratio of the inverse scale (S1 stage 1) on a given B. Book, Chapter 15
(E:fixed-shortfall, lower ratio in E:fixed-ratios).
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleTarget
public import TetrominoDeposition.Cell.FixedTailsTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Graphical

universe u

/-- The good shortfall event of E:fixed-shortfall at duration t and scale B:
all ordinary rewards from x to y with |y| <= A B^2 satisfy the bound with
linear displacement gain eta |x - y| / B. -/
def shortfallGoodSet {Ω : Type*} (N : Ω → Counts) (M : Ω → Bits)
    (v B δ η : ℝ) (t : Time) (A : ℝ) : Set Ω :=
  {ω | ∀ x y q : ℤ, |(y : ℝ)| ≤ A * B ^ 2 →
    q ∈ weightsAt (N ω) (marks (M ω)) 0 t x y →
    (q : ℝ) - (t : ℝ) * v + η * |(x : ℝ) - y| / B ≤ -δ * B}

/-- E:fixed-shortfall (Chapter 15) at base duration t on (0, t]: common δ, η, and for each radius
factor A a probability p > 0 and threshold t₁, before the space. -/
def ScaleShortfallInput (α : unitInterval) (v B : ℝ → ℝ) : Prop :=
  ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
    ∀ A : ℝ, 1 ≤ A → ∃ p t₁ : ℝ, 0 < p ∧ 1 ≤ t₁ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
        ∀ t : Time, t₁ ≤ (t : ℝ) →
          p ≤ P.real (shortfallGoodSet N M (v 0) (B (t : ℝ)) δ η t A)

/-- Stage 1: the lower power ratio on B. Instantiated later at stage 0's exact
B = PhysicalScale.invScale v (with S.B = B for 8D). -/
def PhysicalScaleLowerRatio : Prop :=
  ∀ (α : unitInterval), 0 < (α : ℝ) → ∀ (v B : ℝ → ℝ),
    PhysicalScaleProps v B →
    FixedTailBounds.{u} α v B →
    ScaleShortfallInput.{u} α v B →
    ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ 1 ≤ t₀ ∧
      ∀ s t : ℝ, t₀ ≤ s → s ≤ t → c * (t / s) ^ a ≤ B t / B s

end TetrominoDeposition.Cell

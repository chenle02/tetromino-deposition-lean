/-
Le Chen. Finite excess displacement at two ages under failure of strict drop. Book,
Chapter 16. See the finite test (4).
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusTarget
public import TetrominoDeposition.Cell.ShortfallSupplyTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

universe u

/-- On the physical slab (w, w+l], backward age zero is the output y.
The displacement to the input x is signed. Any route reward q qualifies. -/
def physicalExcessSet {Ω : Type*} (N : Ω → Counts) (M : Ω → Bits)
    (v₀ b : ℝ) (w l : Time) (z L D e : ℝ) : Set Ω :=
  {ω | ∃ x y q : ℤ, q ∈ weightsAt (N ω) (marks (M ω)) w (w + l) x y ∧
    |(y : ℝ) - z| ≤ D * b ^ 2 ∧
    -L ≤ ((q : ℝ) - (l : ℝ) * v₀) / b ∧
    1 + e < ((x : ℝ) - (y : ℝ)) / b ^ 2}

/-- B10. Choose the two ages before the marked space. One triple with the
largest loss L and radius D and smallest excess e covers a finite test list.
The probability bound is separate for each deterministic slab and centre. -/
def PhysicalExcess : Prop :=
  PhysicalModulus.{u} →
  ∀ (α : unitInterval), 0 < (α : ℝ) → ∀ (v B : ℝ → ℝ),
    PhysicalScaleProps v B →
    FixedTailBounds.{u} α v B →
    ScaleShortfallInput.{u} α v B →
    FlatSpatialMoments.{u} α →
    (¬ ∃ J : ℝ, 1 < J ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ T : ℝ, ∀ s : ℝ, T ≤ s →
      (B (J * s)) ^ 2 / (J * s) ≤ θ * ((B s) ^ 2 / s)) →
    ∀ (d₀ : ℕ) (L D e ε ρ T : ℝ),
      0 < L → 0 < D → 0 < e → 0 < ε → 0 < ρ → ρ < 1 →
      ∃ t s : Time, max 1 T ≤ (s : ℝ) ∧ (t : ℝ) = 4 ^ d₀ * (s : ℝ) ∧
        1 / 4 ^ d₀ ≤ (B (s : ℝ)) ^ 2 / (B (t : ℝ)) ^ 2 ∧
        (B (s : ℝ)) ^ 2 / (B (t : ℝ)) ^ 2 ≤ (1 + ρ) / 4 ^ d₀ ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
          ∀ l : Time, l = t ∨ l = s → ∀ (w : Time) (z : ℝ),
            let E := physicalExcessSet N M (v 0) (B (l : ℝ)) w l z L D e
            NullMeasurableSet E P ∧ P.real E ≤ ε

end TetrominoDeposition.Cell

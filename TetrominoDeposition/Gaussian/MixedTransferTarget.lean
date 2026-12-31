/-
Le Chen. Passage from the flat product estimate to the stationary law. G03, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.GaussianTarget
public import TetrominoDeposition.Cell.RecentClocksTarget
public import TetrominoDeposition.Cell.ShortfallSupplyTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Gaussian

open Graphical Cell

universe u

/-- G02 after replacing the gap. One physical horizon for the whole
family of tests at size m. Normalize on the offered set only. -/
def FlatMixed (α : unitInterval) (B : ℝ → ℝ) (β ε : ℝ) : Prop :=
  ∃ N : ℕ → Time, Tendsto (fun m => (N m : ℝ)) atTop atTop ∧
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    c * Real.sqrt m * (m : ℝ)^ε ≤ B (N m) ∧
    Ages.AtFraction.{u} α fun X =>
      let S := fun ω i => scoreFromZero X.N (marks ∘ X.B) .output 0 i (N m) ω
      ∀ k : ℕ, 1 ≤ k → k ≤ m → ∀ (I : Finset ℤ) (hI : I.Nonempty),
        I ⊆ Finset.Icc (-(m : ℤ)) 0 → ∀ f : ℤ → ℝ, I.sup' hI f = 0 →
          |∫ ω, (offered I hI f (S ω) - S ω 0) * (S ω k - S ω 0) ∂X.law| ≤
            C * (m : ℝ) ^ (1-β)

/-- The same physical image of the A02 law enters G01, G03 and G04.
Mixed includes integrability and all offers at every positive length. -/
def MixedTransfer : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ B : ℝ → ℝ, ∀ β ε : ℝ, 0 < β → 0 < ε →
    FlatMixed.{u} α B β ε → RecentClocks.{u} α B → FlatSpatialMoments.{u} α →
    ∀ ν σ : Law,
      (Ages.AtFraction.{u} α fun X =>
        X.FlatLimit ν ∧ X.Invariant ν ∧ physicalLaw X ν = σ) →
      ProfileInput σ →
      let δ := min β (ε/3)
      IsProbabilityMeasure σ ∧ 0 < δ ∧ Mixed σ δ

end TetrominoDeposition.Gaussian

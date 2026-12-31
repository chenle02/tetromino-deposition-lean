/-
Le Chen. Earlier estimates in the forms used in the interior argument. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Target
public import TetrominoDeposition.Shells.Diameter.Data

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (Data Region Uniform Wide)

variable {Ω : Type*} [MeasurableSpace Ω]

def Quiet (D : Data Ω) : Prop :=
  ∀ t : ℝ, ∀ᵐ ω ∂D.law, ∀ z : Cell.Tag, ¬ Launch (D.read ω) t z

def CenteredLayers (μ : Measure AxisZ) (S : Scales) (K : ℝ) : Prop :=
  ∀ ρ δ : ℝ, 0 < ρ → 0 < δ →
    ∀ᶠ M : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      ∀ a : ℝ, ∀ y : ℤ, ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ,
        (∀ i, (ends i).1 ∈ siteWindow y (K*S.W T) ∧ (ends i).2 ∈ siteWindow y (K*S.W T)) →
        Uniform μ δ (Wide a T ((M:ℝ)^(-(1:ℝ)/2)*S.B T) (ρ*S.W T) (.pairs ends))

def LocalSet (a b : ℝ) (A : Set AxisZ) : Prop :=
  MeasurableSet A ∧ (Region.mk a b univ).Local (fun X => X ∈ A)

def Cells {ι : Type} (a b : ℝ) (A : ι → Set AxisZ) : Prop :=
  (∀ i, LocalSet a b (A i)) ∧
  ∀ X, RegularAxis X → ∀ i j, X ∈ A i → X ∈ A j → i = j

def ExteriorTest (μ : Measure AxisZ) : Prop :=
  ∀ {ι κ : Type} [Countable ι] [Countable κ] {a b c d δ : ℝ},
    a < b → b < c → c < d → 0 ≤ δ →
    ∀ (L : ι → Set AxisZ) (R : κ → Set AxisZ) (E : ι → κ → Set AxisZ),
    Cells a b L → Cells c d R →
    (∀ i j, LocalSet b c (E i j) ∧ μ.real (E i j) ≤ δ) →
    μ.real (⋃ i, ⋃ j, L i ∩ R j ∩ E i j) ≤ δ

end TetrominoDeposition.Shells.Interior

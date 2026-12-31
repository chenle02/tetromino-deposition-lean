/-
Le Chen. A mixed moment of the flat profile at one common horizon. G02, Book, Chapter 16.
-/
module

public import Mathlib.Data.Finset.Sort
public import TetrominoDeposition.Gaussian.MixedTransferTarget
public import TetrominoDeposition.Ordered.FamilyTarget
public import TetrominoDeposition.Shells.Variables.Scales

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Gaussian

open Graphical Cell

universe u

namespace FlatSide

/-- List the offered sites in increasing order. The singleton j has offer zero. -/
def experiment (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ) : Ordered.Offers where
  size := A.card
  nonempty := Finset.card_pos.mpr hA
  site := fun i => (A.orderIsoOfFin rfl i).val
  offer := fun i => f (A.orderIsoOfFin rfl i).val
  j := j

/-- X02. Individual price identity at j. Only the experiment at j has to
be allowed. Both squared differences use that diagram and horizon. -/
def Prices (α : unitInterval) (W : ℕ → ℝ) (I : Ordered.Table) (ρ ζ g : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Ages.AtFraction.{u} α fun X =>
    let N := (n : ℝ) ^ (1+ζ)
    let S := fun ω i => scoreFromZero X.N (marks ∘ X.B) .output 0 i N.toNNReal ω
    ∀ (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ),
      A ⊆ Finset.Icc (-(n : ℤ)) 0 → A.max' hA = 0 → 0 < j → j ≤ (n : ℤ) →
      (experiment A hA f j).allowed n (W n) g →
      let L := fun ω => offered A hA f (S ω)
      (I n N ρ (experiment A hA f j)).x =
        (1/2 : ℝ) * ((∫ ω, (L ω - S ω (j+1)) ^ 2 ∂X.law) -
          (∫ ω, (L ω - S ω j) ^ 2 ∂X.law))

/-- X05. Full integrals on the same table as the exchange estimate.
The powers and constants precede all allowed offers. -/
def FullMass (W : ℕ → ℝ) (I : Ordered.Table) (ρ ζ g : ℝ) : Prop :=
  (∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ l : Ordered.Offers, l.allowed n (W n) g →
      let z := I n ((n : ℝ) ^ (1+ζ)) ρ l
      0 ≤ z.x ∧ z.x ≤ C * (n : ℝ) ^ ξ) ∧
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ l : Ordered.Offers, l.allowed n (W n) g →
      let z := I n ((n : ℝ) ^ (1+ζ)) ρ l
      |1 - z.y| ≤ C * (n : ℝ) ^ (-c)

end FlatSide

/-- The exponents, time at size m and constants are common to all
realizations, displacements and normalized real offers at that size. -/
def FlatMixedSupply : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (S : Shells.Variables.Scales) (v : ℝ → ℝ), S.Physical v →
    FlatSpatialMoments.{u} α →
    ∀ (I : Ordered.Table) (ρ ζ g : ℝ), 0 < ρ → 0 < ζ → 0 < g →
      let W := fun n : ℕ => S.W n
      FlatSide.Prices.{u} α W I ρ ζ g → FlatSide.FullMass W I ρ ζ g →
      Ordered.UniformExchange W I ρ ζ g →
      ∃ β ε : ℝ, 0 < β ∧ 0 < ε ∧ FlatMixed.{u} α S.B β ε

end TetrominoDeposition.Gaussian

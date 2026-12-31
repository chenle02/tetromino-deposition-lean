/-
Le Chen. The failure test at a fixed centre, for every price vector. Book,
Chapter 16. A lemma of the proof of P:tt-many, not a statement.
-/
module

public import TetrominoDeposition.Shells.Interior.Cylinder

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Variables (Scales)

/-- One measurable event of prices and clocks which contains every failure, reads for
each price vector only the clocks of the cylinder, and is rare for each price vector.
Prices read outside the cylinder can then be put in. -/
def Covered {m : ℕ} (μ : Measure AxisZ) (a t y W w b h l τ : ℝ) (ends : Fin m → ℤ × ℤ) : Prop :=
  ∃ A : Set ((Fin m → ℝ) × AxisZ), MeasurableSet A ∧
    (∀ X, RegularAxis X → ∀ r, Interior.Fail a t y W w b h l ends r X → (r,X) ∈ A) ∧
    (∀ r, (Diameter.Region.mk a (a+t) (siteWindow y W)).Local (fun X => (r,X) ∈ A)) ∧
    ∀ r, μ.real {X | (r,X) ∈ A} ≤ τ

/-- The test at the radius r: the cylinder has the times [u-6r,u+6r] and the radius
D W_r, the tested paths stay within (D-1) W_r with slack 2p b(r). Failure: some two are
not within ω W_r, or do not meet in some interval of length l r. The tolerance p is
chosen after D, τ, ω, l. -/
def FailTest (μ : Measure AxisZ) (S : Scales) : Prop :=
  ∀ D τ ω l : ℝ, 1 < D → 0 < τ → 0 < ω → 0 < l → l < 12 → ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
    ∀ᶠ r : ℝ in Filter.atTop, ∀ u : ℝ, ∀ y : ℤ, ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ,
      Covered μ (u-6*r) (12*r) y (D*S.W r) ((D-1)*S.W r) (2*p*S.B r) (ω*S.W r) (l*r) τ ends

/-- What M4 has to prove. -/
def FailSupply : Prop :=
  ∀ (μ : Measure AxisZ) [IsProbabilityMeasure μ] (S : Scales) (v : ℝ → ℝ),
    S.Physical v → Interior.Inside μ S → FailTest μ S

end TetrominoDeposition.Exchange

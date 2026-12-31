/-
Le Chen. Probability bounds at one cut and on all layers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Lists

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

/-- A common measurable description on the price and record space.
The second bound allows arbitrary independent prices, and for Hits
a jointly chosen interval endpoint. The lengths and lattice arrays
range over countable sets and can first be fixed by conditioning. -/
def Uniform {R : Type} [MeasurableSpace R] (μ : Measure AxisZ)
    (u : ℝ) (E : R → AxisZ → Prop) : Prop :=
  ∃ A : Set (R × AxisZ), MeasurableSet A ∧
    (∀ X, RegularAxis X → FiniteSearch X → ∀ r, (r,X) ∈ A ↔ E r X) ∧
    (∀ r, μ.real {X | (r,X) ∈ A} ≤ u) ∧
    ∀ ν : Measure R, IsProbabilityMeasure ν → (ν.prod μ).real A ≤ u

/-- One exponent and one constant precede the duration, translate,
list, prices, and interval endpoint. -/
def SmallInterval (μ : Measure AxisZ) (S : Scales) (P K κ : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    let s := T^(1-κ)
    ∀ a : ℝ, ∀ m : ℕ, ∀ l : Layout m, l.fits (T^P) (K*S.W T) →
      Uniform μ (C*T^(-c)) (Hits a T (S.B s) l) ∧
      Uniform μ (C*T^(-c)) (Wide a T (S.B s) (T^(-c)*S.W T) l)

def xi (S : Scales) (d : ℝ) := (1-2*S.b)*d/60
def cutExponent (S : Scales) (d : ℝ) := ((1-2*S.b)*d/12 - xi S d/2)/2

/-- One deterministic cut. The duration threshold may depend on M. -/
def PairCut (μ : Measure AxisZ) (S : Scales) (K : ℝ) : Prop :=
  ∀ d ∈ Ioo (0:ℝ) (min S.a (1/4)), ∃ C : ℝ, 0 < C ∧
    ∀ᶠ M : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      let s := T/M
      ∀ a : ℝ, ∀ c ∈ Icc (before a) (after (a+T)), IsLayer none c →
      ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ,
        (Layout.pairs ends).fits 0 (K*S.W T) →
        Uniform μ (C*(M:ℝ)^(-cutExponent S d))
          (WideAt a T (S.B s) ((M:ℝ)^d*S.W s) c (.pairs ends))

/-- Every layer with a tolerance in units of the large scale. -/
def PairLayers (μ : Measure AxisZ) (S : Scales) (K : ℝ) : Prop :=
  ∀ ρ δ : ℝ, 0 < ρ → 0 < δ →
    ∀ᶠ M : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      ∀ a : ℝ, ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ,
        (Layout.pairs ends).fits 0 (K*S.W T) →
        Uniform μ δ (Wide a T ((M:ℝ)^(-(1:ℝ)/2)*S.B T) (ρ*S.W T) (.pairs ends))

end TetrominoDeposition.Shells.Diameter

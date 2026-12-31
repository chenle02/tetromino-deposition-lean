/-
Le Chen. T:sh-order, I10e. Simultaneous costs, P:sh-bar-count III.3. Book, Chapter 20.
The two inputs of III.2 and the conclusion use Chapter 16. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosTarget
public import TetrominoDeposition.Sh.UprightOrdinaryTarget

@[expose] public section
noncomputable section

open Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright

open Graphical Shells Shells.Variables

universe u

/-- The fixed duration Mr starts at the later physical time e+Mr and
ends at e. Both ordinary layers can be specified at both endpoints. -/
def panel (e : Time) (M r : ℝ) (a b : Layer) : Prop :=
  Anchor.Span a b ∧ time a = -((e : ℝ) + M*r) ∧ time b = -(e : ℝ)

/-- I10d, L:tt-uniform-tilt. Choose a single scaled tilt p and a starting
interval before the event. The terminal site is unrestricted. -/
def UniformTilt (S : Scales) (g : ℝ → ℝ) : Prop :=
  ∀ D P₀ ξ : ℝ, 0 < D → 0 < P₀ → 0 < ξ →
    ∃ C c M₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ M₀ ∧ S.t₀ ≤ r₀ ∧
      ∀ (e : Time) (M r z p : ℝ), M₀ ≤ M → r₀ ≤ r → |p| ≤ P₀ →
        SlabBound.{u} e (M*r) (C * Real.exp (-(c*M))) fun n =>
          ∀ a b, panel e M r a b → ∀ π, path n a b π →
            (π.start : ℝ) ∈ Icc z (z + D * M * S.W r) →
            p * ((π.finish : ℝ) - π.start) / S.B r - cost (g 0) π ≤
              M*r * kappa g (p / S.B r) + ξ * M * S.B r

/-- I10d, L:tt-bins. The two bins are fixed before observing the clocks.
One finite least cost per pair, with the same error for all pairs. -/
def PrescribedBins (S : Scales) (g : ℝ → ℝ) : Prop :=
  ∀ D ξ : ℝ, 0 < D → 0 < ξ →
    ∃ C c ν M₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧ 1 ≤ M₀ ∧ S.t₀ ≤ r₀ ∧
      ∀ (e : Time) (M r z w : ℝ), M₀ ≤ M → r₀ ≤ r → |z-w| ≤ D * M * S.W r →
        SlabBound.{u} e (M*r) (C * Real.exp (-(c * M^ν))) fun n =>
          ∀ a b, panel e M r a b → ∀ i j : ℤ,
            |(i : ℝ) - z| ≤ S.W r → |(j : ℝ) - w| ≤ S.W r →
            let q := ((j : ℝ) - i) / (M*r)
            BddAbove (Dual.values g q) ∧
            ∃ V : ℝ, least (g 0) n a b j i = ↑V ∧
              |V - M*r * Dual.phi g q| ≤ ξ * M * S.B r

end TetrominoDeposition.Sh.Upright

namespace TetrominoDeposition.Sh

open Shells Shells.Variables

/-- III.3 produces exactly the simultaneous input of I11a. Only the
definitions from the ordinary interval statement enter this implication. -/
def UprightSlabCosts.{u} : Prop :=
  UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), Dual.Standing S g → 0 ≤ g 0 →
    Upright.FixedTails.{u} (g 0) S.B → Upright.OneScale.{u} (g 0) S →
    Upright.UniformTilt.{u} S g → Upright.PrescribedBins.{u} S g →
    Upright.SlabCosts.{u} S g

end TetrominoDeposition.Sh

/-
Le Chen. T:sh-order. Transfer to the stationary square anchors. Book, Chapter 20,
P:sh-mixed. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorFlatMixedTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- Transfer the flat estimate at its own horizon and gap to the given
pinned law. The lower power is the lower half of E:sh-paths-R. The
exponent applies to every positive size and all real offers. -/
def AnchorMixedTransfer : Prop :=
  ∀ g b : ℝ → ℝ, FlatComparison.Speed.{u} g → AnchorInverse g b →
    ∀ aStar R t₀ : ℝ, 0 < aStar → 1 ≤ R → 1 ≤ t₀ →
      (∀ s t : ℝ, t₀ ≤ s → s ≤ t → (t / s) ^ aStar / R ≤ b t / b s) →
      ∀ a ζ σx : ℝ, 0 < a → 0 < ζ → ζ < 1 / 2 → 0 < σx →
        FlatComparison.Estimate.{u} g b a ζ σx →
        ∀ σ : Gaussian.Law, AnchorAttains.{u} 0 σ → CommonPast.{u} 0 σ →
          let δ := min σx (min (a / 2) (min (1 / 2) (aStar * ζ / 3)))
          0 < δ ∧ δ ≤ 1 / 2 ∧ Gaussian.Mixed σ δ

end TetrominoDeposition.Sh

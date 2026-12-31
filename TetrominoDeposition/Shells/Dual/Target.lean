/-
Le Chen. The deterministic dual and `Shape.Valid`. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Dual.Lemmas

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Shells.Dual

open Variables (Scales Shape kappa)

/-- B₀ first, then the slope constant C, then every large r₀. The cone,
δ, F.C and m may depend on r₀. The slope is a maximizer at q* = u_{r₀},
not necessarily the largest one. -/
def DeterministicDual : Prop :=
  ∀ (S : Scales) (v : ℝ → ℝ), Standing S v →
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ r₀ in atTop, ∃ F : Shape,
      F.Valid S v B₀ ∧ F.q = S.u r₀ ∧ F.slope ≤ C / S.B r₀ ∧
      (∀ p, p * F.q - kappa v p ≤ F.slope * F.q - kappa v F.slope) ∧
      ∀ x, F.q ≤ |x| → F.Φ 1 x = F.slope * |x| - kappa v F.slope

end TetrominoDeposition.Shells.Dual

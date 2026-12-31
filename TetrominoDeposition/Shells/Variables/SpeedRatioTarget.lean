/-
Le Chen. The speed at two slopes, from the scales with both powers. Book, Chapter 16
(for E:tt-dual). Also the growth of K_r(P₀) = r κ(P₀/b(r)) / b(r), used for
E:tt-prescribe and E:tt-given-mean.
-/
module

public import TetrominoDeposition.Shells.Variables.Scales

@[expose] public section
noncomputable section

open Filter

namespace TetrominoDeposition.Shells.Variables

/-- σ = 1/b_* - 2 of the book, where b_* is the upper exponent `S.b` of E:tt-R. -/
def Scales.sigma (S : Scales) : ℝ := 1 / S.b - 2

/-- For physical scales: σ > 0; the ratio of the speed gains at two slopes up
to 1/b(t₀); and the lower bound on K_r(P₀) with one constant c for
all P₀ ≥ 1, where the threshold on r may depend on P₀. -/
def SpeedRatio : Prop :=
  ∀ (S : Scales) (v : ℝ → ℝ), S.Physical v →
    0 < S.sigma ∧
    (∃ C : ℝ, 0 < C ∧ ∀ h H : ℝ, 0 < h → h ≤ H → H ≤ 1 / S.B S.t₀ →
      0 < kappa v H ∧ kappa v h / kappa v H ≤ C * (h / H) ^ (1 + S.sigma)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ P₀ : ℝ, 1 ≤ P₀ → ∀ᶠ r : ℝ in atTop,
      c * P₀ ^ (1 + S.sigma) ≤ r * kappa v (P₀ / S.B r) / S.B r

end TetrominoDeposition.Shells.Variables

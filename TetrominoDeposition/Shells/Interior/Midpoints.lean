/-
Le Chen. A tight cover and separation of two independent copies. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Own

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

open Variables (Scales)

/-- Choose the number of intervals before their width. -/
def Cover (μ : Measure AxisZ) (S : Scales) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ h : ℝ, 0 < h →
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ᶠ t : ℝ in Filter.atTop, ∀ b ∈ Ioc (0:ℝ) b₀,
    ∀ a : ℝ, ∀ y : ℤ, ∃ E, Reads (fun X =>
      ¬ Covered M (h*S.W t) (Mid a t y (K*S.W t) (b*S.B t) X)) E ∧ μ.real E ≤ δ

/-- Arbitrarily small chance of a close pair in two independent systems.
Both endpoint sets are centred at the same deterministic site. -/
def Separation (μ : Measure AxisZ) (S : Scales) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ δ : ℝ, 0 < δ → ∃ h b : ℝ, 0 < h ∧ 0 < b ∧
    ∀ᶠ t : ℝ in Filter.atTop, ∀ a : ℝ, ∀ y : ℤ, ∃ E,
      ReadsPair (fun X => let Y := Mid a t y (K*S.W t) (b*S.B t)
        Near (h*S.W t) (Y X.1) (Y X.2)) E ∧ (μ.prod μ).real E ≤ δ

end TetrominoDeposition.Shells.Interior

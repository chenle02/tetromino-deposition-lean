/-
Le Chen. Unit A3 AffineCombination: closure of the target `AffineCombination` from
`translates_of_offset` and `small_of_translates`.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.TranslatesProof
public import TetrominoDeposition.Speed.AffineCombination.SmallFinal

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed

open Rays

universe v

theorem affineCombination : AffineCombination.{v} := by
  intro Ω _ X l r u ν h w hp
  have htr : ∀ θ : ℝ, |θ| = h / 4 → Translates X (u + θ) u ν := by
    intro θ hθ
    apply Rays.A3.translates_of_offset hp
    unfold Rays.offset
    rcases eq_or_eq_neg_of_abs_eq hθ with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
  refine ⟨htr, ?_⟩
  intro μ₁ μ₂ hlaw1 hlaw2 heL heR
  exact Rays.A3.small_of_translates w hp hlaw1 hlaw2 heL heR htr

end TetrominoDeposition.Speed

/-
Bridge from the `KSecantInput` to secants of `X.speed`. Since `K s = X.speed s - X.speed 0`,
subtracting the constant `X.speed 0` cancels in secants, so `KSecantInput` gives the `b = 1`
slope sequences with the same secant separation on `X.speed`, with `P, c` independent of the
fraction `α`.
-/
module

public import TetrominoDeposition.Mix.KSecantTarget
public import TetrominoDeposition.Cell.LocalCoverTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Cell.SpatialTest (secant)

lemma kSecant_speed_sequences (hK : KSecantInput.{v}) :
    ∃ P c : ℝ, 1 ≤ P ∧ 0 < c ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), ∃ u β : ℕ → ℝ, ∀ j : ℕ,
        0 < u (j + 1) ∧ u (j + 1) < β j ∧ β j < u j ∧ u j ≤ 1 / 2 ∧
          c * (2 : ℝ) ^ (-(P * j)) ≤ min (β j - u (j + 1)) (u j - β j) *
            (secant X.speed (β j) (u j) - secant X.speed (u (j + 1)) (β j)) := by
  obtain ⟨P, c, hP, hc, h⟩ := hK
  refine ⟨P, c, hP, hc, fun S _ X => ?_⟩
  obtain ⟨u, β, hu⟩ := h S X
  refine ⟨u, β, fun j => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hu j
  refine ⟨h1, h2, h3, h4, ?_⟩
  simpa only [secant, sub_sub_sub_cancel_right] using h5

end TetrominoDeposition.Mix

/- Named secant input for A4 Step 1 (`UniformRange`), statements only. The input is the `b = 1`
sticky `K`-secant sequence of `L:mix-cover` (Chapter 19, "take the sticky secants of
`P:power-secants` with `K` for `κ` and `Δ_j = e_1 b^P 2^{-Pj}`", Book), specialized to `b = 1`. For
`K(u) = X.speed u - X.speed 0` (so secants are those of `X.speed` shifted by `X.speed 0`), both the
slope scale `b = 1` and the constants `P, c` are independent of the fraction `α`. Constants `P, c`
come before the space and the diagram; the slope sequences may depend on the diagram, as in
`Ages.Diagram.Secants` and `P:power-secants` (`K'(u_j) = a_j`). -/
module

public import TetrominoDeposition.Mix.SetGainTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)

/-- The `b = 1` `K`-secant input of `L:mix-cover` with `K(u) = X.speed u - X.speed 0` and
`P, c` independent of the fraction `α`. There are `P ≥ 1` and `c > 0` chosen before the
sample space and diagram such that for every diagram `X` there are slope sequences `u, β`
with `x = u (j+1) < y = β j < z = u j ≤ 1/2` and
`min (y - x) (z - y) * (right - left) ≥ c * (2:ℝ)^(-P * j)`, where `left` and `right` are
the secants of `K` on `[x, y]` and `[y, z]`. At `b = 1` the factor `b ^ P` is `1`. -/
def KSecantInput.{v} : Prop :=
  ∃ P c : ℝ, 1 ≤ P ∧ 0 < c ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), ∃ u β : ℕ → ℝ, ∀ j : ℕ,
      let x := u (j + 1)
      let y := β j
      let z := u j
      let K := fun s : ℝ => X.speed s - X.speed 0
      let left := (K y - K x) / (y - x)
      let right := (K z - K y) / (z - y)
      0 < x ∧ x < y ∧ y < z ∧ z ≤ 1 / 2 ∧
        c * (2 : ℝ) ^ (-(P * j)) ≤ min (y - x) (z - y) * (right - left)

end TetrominoDeposition.Mix

/- General `b ∈ (0, 1]` form of the sticky `K`-secant input of `L:mix-cover`, statements only.
Book, Chapter 19 (`L:mix-cover`: sticky secants of `P:power-secants` with `K` for `κ`, `Δ_j = e_1
b^P 2^{-Pj}`). `UniformSpatialSlope` and `UniformRange` share this family of secant inputs: `P, c`
independent of `α` and of `b`, while `u, β` may depend on `X` and `b` (as in `P:power-secants`
where `u_j` solves `K'(u_j) = a_j`). At `b = 1` this gives the `KSecantInput`. No proof of
`KSecantsAll` is claimed here. -/
module

public import TetrominoDeposition.Mix.KSecantTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)

/-- All `b ∈ (0, 1]` `K`-secant input with `K(u) = X.speed u - X.speed 0` and constants
`P, c` chosen before `b`, before the fraction `α` and before the space and diagram. For
every `b ∈ (0, 1]` and every diagram there are slope sequences `u, β` with
`0 < u(j+1) < β j < u j ≤ b/2` and `min(y - x, z - y) * (right - left) ≥ c b^P 2^(-P j)`. -/
def KSecantsAll.{v} : Prop :=
  ∃ P c : ℝ, 1 ≤ P ∧ 0 < c ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), ∀ b ∈ Ioc (0 : ℝ) 1,
      ∃ u β : ℕ → ℝ, ∀ j : ℕ,
        let x := u (j + 1)
        let y := β j
        let z := u j
        let K := fun s : ℝ => X.speed s - X.speed 0
        let left := (K y - K x) / (y - x)
        let right := (K z - K y) / (z - y)
        0 < x ∧ x < y ∧ y < z ∧ z ≤ b / 2 ∧
          c * b ^ P * (2 : ℝ) ^ (-(P * j)) ≤ min (y - x) (z - y) * (right - left)

end TetrominoDeposition.Mix

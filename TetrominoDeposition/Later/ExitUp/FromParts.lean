/-
Le Chen. T:exit-up. Use one Brownian realization for both the rate
estimate and the variance expansion of the limiting curve.
-/
module

public import TetrominoDeposition.Later.ExitUp.SplitTarget

@[expose] public section
set_option autoImplicit false

namespace TetrominoDeposition.Later.Crossover.Parts

theorem fromParts : FromParts := by
  intro a b c d e f g V U hV hU
  have data := a V U hV hU
  have ratios := c b.1 V U data
  obtain ⟨Ω, m, P, hP, N, W, h, eq⟩ := data.2.2.1
  have shape : InitialShape U := by
    rw [eq]
    exact f _ _ (b.2 Ω P N W h) (e d Ω P N W h)
  exact ⟨shape.1, shape.2, g V U ratios shape⟩

end TetrominoDeposition.Later.Crossover.Parts

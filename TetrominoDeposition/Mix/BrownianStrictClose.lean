/-
Le Chen. The last step of `BrownianStrict`: from the affine rays at α = 0 and the strict chord
common to all positive fractions (`UniformStrict`, unit F4). The shape of the speed at α = 0
is in `Mix/ZeroShape.lean`. The rays are a hypothesis here; their targets are `ZeroTails`,
`ZeroPaths` and `ZeroExclusion`.
-/
module

public import TetrominoDeposition.Mix.BrownianStrictTarget
public import TetrominoDeposition.Mix.PowerTarget
import TetrominoDeposition.Mix.ZeroShape
import TetrominoDeposition.Speed.StrictFromRays

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix

universe u

/-- **P:power-strict at α = 0**, from the affine rays there and the common chord. -/
theorem brownianStrict_of (hr : ∀ g : ℝ → ℝ, ScoreSpeed.{u} 0 g → Speed.AffineRays g)
    (hs : UniformStrict.{u}) : BrownianStrict.{u} := by
  obtain ⟨g, hg, -⟩ := ZeroShape.speed_limit.{u}
  obtain ⟨conv, even, low, chord⟩ := ZeroShape.speed_shape hg
  obtain ⟨ω, h0, h1, hω⟩ := hs
  have c := chord _ hω
  exact ⟨g, hg, hr g hg, ω / 2, by linarith, Speed.strict_of_rays conv even low (hr g hg)
    (by linarith) (by linarith : ω / 2 < 1) (by linarith)⟩

end TetrominoDeposition.Mix

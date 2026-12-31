/-
Le Chen. The affine rays at the Brownian endpoint: the three parts of the interface joined,
and the form in which only the exclusion remains.
-/
module

public import TetrominoDeposition.Mix.ZeroStrip.Closure

@[expose] public section

namespace TetrominoDeposition.Mix

universe u

/-- The two halves of part (a) give the interface. -/
theorem interface_of_halves (tails : ZeroTails.{u}) (paths : ZeroPaths.{u}) {g : ℝ → ℝ}
    (hg : ScoreSpeed.{u} 0 g) : ZeroInterface.{u} g :=
  fun S _ P _ N W h l r b ν η hp =>
    have t := tails g hg S P N W h l r b ν η hp
    ⟨t,paths g hg S P N W h l r b ν η hp t⟩

/-- **The affine rays at α = 0 from the three parts.** -/
theorem rays_of_parts (tails : ZeroTails.{u}) (paths : ZeroPaths.{u}) (excl : ZeroExclusion.{u})
    (g : ℝ → ℝ) (hg : ScoreSpeed.{u} 0 g) : Speed.AffineRays g :=
  excl g hg (interface_of_halves tails paths hg)

/-- Since the tails and the paths are theorems, only the exclusion is left as a hypothesis. -/
theorem rays_of_exclusion (excl : ZeroExclusion.{u}) (g : ℝ → ℝ) (hg : ScoreSpeed.{u} 0 g) :
    Speed.AffineRays g := rays_of_parts zeroTails zeroPaths excl g hg

end TetrominoDeposition.Mix

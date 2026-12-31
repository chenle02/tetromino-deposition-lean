/-
Le Chen. Definitions only: a noise with its mean, its variance and
exponential moments of every order. `StickyNoise` has the orders |θ| ≤ 1 only. Book, Chapters
4 and 19.
-/
module

public import TetrominoDeposition.Mix.RedrawTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Mix

open Graphical (Counts)

/-- The noise is centred with variance v per unit of time. At the sticky fraction α one has
v = 1 - α. The bound θ² e^|θ| / 2 on the rate of the log moment serves every fraction. -/
structure CentredNoise {Ω : Type*} [MeasurableSpace Ω] (v : ℝ) (P : Measure Ω)
    (N : Ω → Counts) (W : Ω → Noise) : Prop extends StickyNoise P N W where
  square : ∀ i s t, s ≤ t → MemLp (fun ω => W ω i t - W ω i s) 2 P
  mean : ∀ i s t, s ≤ t → (∫ ω, (W ω i t - W ω i s) ∂P) = 0
  second : ∀ i s t, s ≤ t → (∫ ω, (W ω i t - W ω i s) ^ 2 ∂P) = v * ((t : ℝ) - s)
  moments : ∀ i s t, s ≤ t → ∀ θ : ℝ,
    Integrable (fun ω => Real.exp (θ * (W ω i t - W ω i s))) P ∧
    (∫ ω, Real.exp (θ * (W ω i t - W ω i s)) ∂P) ≤
      Real.exp (((t : ℝ) - s) * (θ ^ 2 * Real.exp |θ| / 2))

end TetrominoDeposition.Mix

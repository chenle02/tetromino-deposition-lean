/-
Le Chen. Heights on the line driven by a noise at each site and by rate-one clocks, statement
only. Book, Chapters 1 and 14: the Brownian process at α = 0. The noise and the reward are
arbitrary here.
-/
module

public import TetrominoDeposition.Mix.NoiseModel

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time Profile good)

/-- Steps, site at the cut a, and reward of every path to the output x at age t. -/
def noiseRoutes (r : ℝ) (n : Counts) (w : Noise) (a t : Time) (x : ℤ) :
    Set (List ℤ × ℤ × ℝ) :=
  {p | NoiseRoute r n w a true t x p.1 p.2.1 p.2.2}

/-- Unit E2. For each reward there is one measurable reader of clocks, noise and initial
profile. On all good clocks, for every càdlàg noise and every profile, it is the only
trajectory. From every cut a, its value is the largest over the finitely many paths down to a
of the height there plus the reward. The cut a = 0 gives the formula from the profile f. -/
def NoiseConstruction : Prop :=
  ∀ r : ℝ, ∃ U : Counts × Noise × Profile ℝ → ℤ → Time → ℝ,
    (∀ i t, Measurable fun z => U z i t) ∧
    ∀ n, good n → ∀ w : Noise, (∀ i, IsCadlag (w i)) → ∀ f : Profile ℝ,
      NoisePath r n w f (U (n, w, f)) ∧
      (∀ h, NoisePath r n w f h → h = U (n, w, f)) ∧
      ∀ a t, a ≤ t → ∀ x, (noiseRoutes r n w a t x).Finite ∧
        IsGreatest ((fun p => U (n, w, f) p.2.1 a + p.2.2) '' noiseRoutes r n w a t x)
          (U (n, w, f) x t)

end TetrominoDeposition.Mix

/-
Le Chen. Statement only: L:mix-local (E:mix-33), restricting the
maximization in sticky units, with constants common to all fractions 0 < α ≤ 1. Book, Chapter
19.
-/
module

public import TetrominoDeposition.Mix.DisplacementTarget
public import TetrominoDeposition.Endgame.LocalInputs

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Graphical (Profile)
open Endgame (Cut Moment)

/-- The only property of the incoming profile that is used. The q-th moment of its largest
increment from a deterministic site y within the distance m is at most U q m^(q/2). -/
def RoughBy (U : ℕ → ℝ) (μ : Gaussian.Law) : Prop :=
  ∀ (q m : ℕ) (y : ℤ), 1 ≤ q → 1 ≤ m →
    Integrable (fun P => Gaussian.oscillation m y P ^ q) μ ∧
      ∫ P, Gaussian.oscillation m y P ^ q ∂μ ≤ U q * (m:ℝ) ^ ((q:ℝ) / 2)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- Some winning path to y at the sticky age s, from the profile P in sticky units, has its
start (`Cut.start`) or one of its sites (`Cut.path`) farther than r from y. Every winner counts,
also at a tie. The heights of the diagram are physical, so P is divided by √α. -/
def strays (k : Cut) (s : ℝ) (y : ℤ) (r : ℝ) : Set (Profile ℝ × S) :=
  {z | Endgame.missed k y r (X.N z.2) (X.B z.2) (X.physical s) (fun i => z.1 i / X.d)}

/-- The loss, in sticky units, when only paths that do not stray are allowed. The S drift is the
same for all paths, so it cancels. -/
def restrictLoss (k : Cut) (s : ℝ) (y : ℤ) (r : ℝ) (z : Profile ℝ × S) : ℝ :=
  X.d * Endgame.height (X.N z.2) (X.B z.2) (X.physical s) y (fun i => z.1 i / X.d) -
    X.d * Endgame.limited k y r (X.N z.2) (X.B z.2) (X.physical s) (fun i => z.1 i / X.d)

/-- **L:mix-local** in sticky units. A is the scale at the age n ≥ 1, and the profile is
independent of the clocks. At each age s ≤ 2n and each site y, `X.current s y` is the gain
Γ_s(y; P). Its q-th moment is at most M q A^q. A winner starts beyond mA² with probability at
most J q m^(-q), and visits a site beyond mA² with probability at most J q n m^(-q). Either
restriction at a radius mA² with m ≥ max(1, c n^ε) costs at most a power n^(-H) in every moment.
The constants M, J, E depend only on the moment constants U of the profile. -/
def UniformRestriction.{v} : Prop :=
  ∀ U : ℕ → ℝ, ∃ (M J : ℝ → ℝ) (E : ℝ → ℝ → ℝ → ℝ → ℝ),
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (n A : ℝ), 1 ≤ n → IsScale X n A →
    ∀ (μ : Gaussian.Law) [IsProbabilityMeasure μ], RoughBy U μ →
    ∀ s : ℝ, 0 ≤ s → s ≤ 2 * n → ∀ (y : ℤ) (q : ℝ), 1 ≤ q →
      Moment (μ.prod X.law) (X.current s y) q (M q) A ∧
      (∀ m : ℝ, 1 ≤ m →
        (μ.prod X.law).real (strays X .start s y (m * A ^ 2)) ≤ J q * m ^ (-q) ∧
        (μ.prod X.law).real (strays X .path s y (m * A ^ 2)) ≤ J q * n * m ^ (-q)) ∧
      ∀ H c ε : ℝ, 0 < H → 0 < c → 0 < ε → ∀ m : ℝ, 1 ≤ m → c * n ^ ε ≤ m → ∀ k : Cut,
        Moment (μ.prod X.law) (restrictLoss X k s y (m * A ^ 2)) q (E q H c ε) (n ^ (-H))

/-- Gaussian walks whose variance per step is at most a given D₊ have common moment constants.
With `UniformRestriction` this makes the constants common for all variances D in [D₋, D₊]. -/
def WalkRough : Prop :=
  ∀ hi : ℝ≥0, ∃ U : ℕ → ℝ, ∀ D : ℝ≥0, D ≤ hi →
    ∀ (ν : Gaussian.Law) [IsProbabilityMeasure ν], Gaussian.Walk ν D → RoughBy U ν

/-- The unit G2. The displacement bound of B7 is its only input. -/
def RestrictionSupply.{v} : Prop :=
  WalkRough ∧ (UniformDisplacement.{v} → UniformRestriction.{v})

end TetrominoDeposition.Mix

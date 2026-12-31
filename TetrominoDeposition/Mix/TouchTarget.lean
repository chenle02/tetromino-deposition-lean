/-
Le Chen. Statement only: contact at a price, read from the paths of the
sticky layer. The replacement of clocks acts on that layer, and the time near a tie is stated
on `Ages.Diagram`; this joins the two. Book, Chapter 15 (E:fixed-contact) at the scales of
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.PriceTarget
public import TetrominoDeposition.Mix.BridgeTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)
open Ages (Diagram)

section Paths

variable (d : ℝ) (n : Counts) (w : Noise)

/-- The rewards of the paths from the output x at age t down to the site i at the cut r. -/
def pathRewards (r t : Time) (x i : ℤ) : Set ℝ :=
  {q | ∃ c : List ℤ, (c, i, q) ∈ noiseRoutes d n w r t x}

/-- The best of these rewards. It is ⊥ if no path reaches i. -/
def pathBest (r t : Time) (x i : ℤ) : WithBot ℝ := by
  classical
  exact if (pathRewards d n w r t x i).Nonempty then
    ((sSup (pathRewards d n w r t x i) : ℝ) : WithBot ℝ) else ⊥

/-- The best reward from the output x at age t down to age zero, over all sites there. -/
def pathRest (t : Time) (x : ℤ) : ℝ := sSup {q | ∃ i : ℤ, q ∈ pathRewards d n w 0 t x i}

/-- Ψ_i at the cut r: the better of the two sources 0 and m, with the price p on the second. -/
def pathJoint (T r : Time) (m : ℕ) (p : ℝ) (i : ℤ) : WithBot ℝ :=
  max (pathBest d n w r T 0 i) (pathBest d n w r T m i + (p : WithBot ℝ))

/-- The site i has the colour of the source 0: that source attains the score, ties included, or
i is at most zero and neither source reaches it. -/
def pathLeft (T r : Time) (m : ℕ) (p : ℝ) (i : ℤ) : Prop :=
  (∃ v : ℝ, pathBest d n w r T 0 i = v ∧ pathBest d n w r T m i + (p : WithBot ℝ) ≤ v) ∨
    (i ≤ 0 ∧ pathBest d n w r T 0 i = ⊥ ∧ pathBest d n w r T m i = ⊥)

/-- The last site with the colour of the source 0. -/
def pathCut (T r : Time) (m : ℕ) (p : ℝ) : ℤ := sSup {i | pathLeft d n w T r m p i}

/-- The site i is within h of the best of the two sources. -/
def pathNear (T r : Time) (m : ℕ) (p h : ℝ) (i : ℤ) : Prop :=
  ((max (pathRest d n w T 0) (p + pathRest d n w T m) - h : ℝ) : WithBot ℝ) ≤
    pathJoint d n w T r m p i + (pathRest d n w r i : WithBot ℝ)

/-- Contact at the price p with the allowance h: both sites next to the change of colour are
within h of the best. -/
def PathContact (T r : Time) (m : ℕ) (p h : ℝ) : Prop :=
  pathNear d n w T r m p h (pathCut d n w T r m p) ∧
    pathNear d n w T r m p h (pathCut d n w T r m p + 1)

end Paths

/-- Contact through path scores. On one full event, for all ages, cuts, distances, prices and
allowances: the change of colour, the contact and the near winners of `Mix/PriceTarget.lean` are
those of the paths of the sticky layer, at the price √α a. -/
def TouchPaths.{v} : Prop :=
  ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), ∀ᵐ ω ∂X.law,
    ∀ T r : Time, r ≤ T → ∀ (m : ℕ) (a : ℤ),
      Cell.IncrementSupply.cut (X.N ω) (Cell.marks (X.B ω)) (X.physical T) (X.physical r) m a =
        pathCut X.d (eClocks X ω) (sNoise X ω) T r m (X.d * a) ∧
      ∀ h : ℝ,
        (ω ∈ touches X T r m a h ↔
          PathContact X.d (eClocks X ω) (sNoise X ω) T r m (X.d * a) h) ∧
        nearCount X T r m a h ω =
          ({i : ℤ | pathNear X.d (eClocks X ω) (sNoise X ω) T r m (X.d * a) h i}.ncard : ℝ≥0∞)

end TetrominoDeposition.Mix

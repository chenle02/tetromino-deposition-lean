/-
Le Chen. Near maximizers relative to their own endpoints. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

open Diameter (slab)
open Variables (Scales)

/-- The path uses its own pair. The maximum is unrestricted in space.
A finite value requires attainment. -/
def Own (a t y w d : ℝ) (X : AxisZ) (p : History) : Prop :=
  p.start ∈ siteWindow y w ∧ p.finish ∈ siteWindow y w ∧
    Contender (slab a t X) (Pairs (m := 1) (fun _ => (p.start,p.finish)) (fun _ => 0)) d p

def middle (a t : ℝ) := before (a+t/2)

def Mid (a t y w d : ℝ) (X : AxisZ) : Set ℤ :=
  {i | ∃ p, Own a t y w d X p ∧ p.site (middle a t) = i}

/-- A cover by closed intervals of length at most h. For integer sites
each nonempty interval can start at its smallest covered site. -/
def Covered (M : ℕ) (h : ℝ) (Y : Set ℤ) : Prop :=
  ∃ left : Fin M → ℤ, ∀ i ∈ Y, ∃ j, (i:ℝ) ∈ Icc (left j : ℝ) (left j+h)

/-- The joint test uses the same pair of copies at every site. -/
def Near (w : ℝ) (Y Z : Set ℤ) : Prop :=
  ∃ i ∈ Y, ∃ j ∈ Z, |(i:ℝ)-j| ≤ w

end TetrominoDeposition.Shells.Interior

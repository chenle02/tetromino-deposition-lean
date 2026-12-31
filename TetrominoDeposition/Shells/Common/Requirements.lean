/-
Le Chen. The three requirements on one changed field. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.ReaderTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)

/-- Both endpoints are free within the closed band. -/
def Segment (u b y w : ℝ) (X : AxisZ) (p : History) : Prop :=
  p.Valid X none ∧ before u ≤ p.first ∧ p.last ≤ after (u+b) ∧
    p.Confined none (siteWindow y w)

/-- B and W are the physical scales at r. A stay uses its launch.
The same output satisfies all requirements simultaneously. -/
def Requirements (v B W m u y b L h : ℝ) (X : AxisZ) : Prop :=
  (∃ p, Success v u (u+b) (W+1) h y X p) ∧
  (∀ p, Segment u b y (3*W) X p → p.centered v ≤ L) ∧
  ¬ TwoUses v u (u+b) (3*W) (h-m*B) y y X ∧
  ∀ p, Segment u b y (3*W) X p →
    W ≤ |(p.displacement:ℝ)| → p.centered v ≤ -4*L

end TetrominoDeposition.Shells.Common

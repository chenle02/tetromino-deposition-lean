/-
Le Chen. Square V.3, band alternatives with the square step count. Book, Chapter 20. Adapted
from Shells.Interior.Flow and Shells.Crossings.
-/
module

public import TetrominoDeposition.Sh.AnchorPanelTarget
public import TetrominoDeposition.Sh.Anchor.Base
public import TetrominoDeposition.Shells.Interior.Flow

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Sh.PanelBands

open Cell (AxisZ)
open Shells
open Shells.Interior (Vertex)

def Crossing (v a b d : ℝ) (X : AxisZ) (p : History) : Prop :=
  p.Across X none (before a) (after b) ∧ Refill.cost v p ≤ d

def BoxCrossing (v a b d : ℝ) (J : Set ℤ) (X : AxisZ) (p : History) : Prop :=
  Crossing v a b d X p ∧ p.Confined none J

def ManyCrossings (v a b d : ℝ) (J : Set ℤ) (k : ℕ) (X : AxisZ) : Prop :=
  ∃ p : Fin k → History, (∀ i, BoxCrossing v a b d J X (p i)) ∧
    Pairwise (fun i j => (p i).Apart (p j) none)

/-- A finite weighted list. Repeated vertices add their weights. -/
def Light (a b v d : ℝ) (J : Set ℤ) (X : AxisZ) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → Layer) (i : Fin n → ℤ) (w : Fin n → ℝ),
    (∀ j, Vertex a b J X (c j) (i j) ∧ 0 ≤ w j) ∧
    (∑ j, w j) < k ∧
    ∀ p, BoxCrossing v a b d J X p →
      1 ≤ ∑ j, if p.site (c j) = i j then w j else 0

/-- The rounded crossings satisfy a total cost bound. A further
argument is needed to select individually cheap paths. -/
def Packed (a b v d : ℝ) (J : Set ℤ) (X : AxisZ) (k : ℕ) : Prop :=
  ∃ p : Fin k → History,
    (∀ j, (p j).Across X none (before a) (after b) ∧ (p j).Confined none J) ∧
    Pairwise (fun i j => (p i).Apart (p j) none) ∧
    (∑ j, Refill.cost v (p j)) ≤ k*d

/-- Conditional only on regularity and the cutting laws of S0. -/
def BandFlow : Prop :=
  ∀ X, RegularAxis X → Cutting X →
    ∀ a b : ℝ, a < b → ∀ J : Set ℤ, J.Finite →
    ∀ v d : ℝ, ∀ k : ℕ, 0 < k →
      Light a b v d J X k ∨ Packed a b v d J X k

end TetrominoDeposition.Sh.PanelBands

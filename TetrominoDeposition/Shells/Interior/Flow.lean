/-
Le Chen. Fractional vertex covers and disjoint crossings. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Crossings

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)

/-- Vertices at either face or either side of a launch in the box. -/
def Vertex (a b : ℝ) (J : Set ℤ) (X : AxisZ) (c : Layer) (i : ℤ) : Prop :=
  i ∈ J ∧ (c = before a ∨ c = after b ∨
    ∃ t ∈ Icc a b, ∃ z ∈ J, ∃ e, Launch X t (z,e) ∧ (c = before t ∨ c = after t))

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
    (∑ j, (p j).cost v) ≤ k*d

/-- Conditional only on regularity and the cutting laws of S0. -/
def BandFlow : Prop :=
  ∀ X, RegularAxis X → Cutting X →
    ∀ a b : ℝ, a < b → ∀ J : Set ℤ, J.Finite →
    ∀ v d : ℝ, ∀ k : ℕ, 0 < k →
      Light a b v d J X k ∨ Packed a b v d J X k

end TetrominoDeposition.Shells.Interior

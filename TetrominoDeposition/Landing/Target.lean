/-
Book, Chapters 1 and 2. Geometry uses actual cells on the line or a ring. The only project
import is the statement of the graphical construction.
-/
module

public import Mathlib.Data.ZMod.Basic
public import TetrominoDeposition.Graphical.Target

@[expose] public section
noncomputable section

open Function Set TetrominoDeposition.Graphical

namespace TetrominoDeposition.Landing

variable {X : Type} [Ring X]

/- Chapter 1. A candidate bottom row is an arbitrary integer. -/

def move (a : X) (y : ℤ) (z : ℤ × ℕ) : X × ℤ := (a + z.1, y + z.2)

def placement (g : Mark) (a : X) (y : ℤ) : Set (X × ℤ) :=
  move a y '' (piece g.1 : Set (ℤ × ℕ))

def occupied (v : X → Column) (x : X) (z : ℤ) : Prop :=
  ∃ r ∈ v x, z = (r : ℤ)

def Valid (v : X → Column) (g : Mark) (a : X) (y : ℤ) : Prop :=
  InjOn (move a y) (piece g.1 : Set (ℤ × ℕ)) ∧
  ∀ p ∈ placement g a y, 0 ≤ p.2 ∧ ¬occupied v p.1 p.2

def Floor (g : Mark) (a : X) (y : ℤ) : Prop :=
  ∃ p ∈ placement g a y, p.2 - 1 < 0

def Below (v : X → Column) (g : Mark) (a : X) (y : ℤ) (x : X) : Prop :=
  ∃ p ∈ placement g a y, p.1 = x ∧ occupied v x (p.2 - 1)

def Lateral (v : X → Column) (g : Mark) (a : X) (y : ℤ) : Prop :=
  ∃ p ∈ placement g a y, occupied v (p.1 - 1) p.2 ∨ occupied v (p.1 + 1) p.2

def stops (v : X → Column) (g : Mark) (a : X) (y : ℤ) : Prop :=
  Valid v g a y ∧ (Floor g a y ∨ (∃ x, Below v g a y x) ∨
    (g.2 = true ∧ Lateral v g a y))

/- Chapter 2. Compare the geometric choice with the formula. -/

def width (g : Mark) := 1 + (piece g.1).sup fun z => z.1.toNat

def bottom (g : Mark) (j : ℤ) :=
  if h : (rows g j).Nonempty then (rows g j).min' h else 0

/-- All cells of the translated piece are adjoined, including across a seam.
The final maximum runs over offsets even if two read the same column. -/
def Result (v : X → Column) (g : Mark) (a : X) (y : ℤ) : Prop :=
  let w : Profile Column := fun j => v (a + j)
  ∃ V : X → Column,
    (∀ x r, r ∈ V x ↔ r ∈ v x ∨ (x, (r : ℤ)) ∈ placement g a y) ∧
    (∀ x, (∀ j ∈ footprint g, a + j ≠ x) → V x = v x) ∧
    ∀ j ∈ footprint g, V (a+j) = deposit g j w ∧
      top (V (a+j)) = raise g j (top ∘ w) ∧
      IsGreatest ((fun c => (top (w c) : ℤ) + weight g j c) '' (readers g : Set ℤ))
        (top (V (a+j)) : ℤ)

def Highest (v : X → Column) (g : Mark) (a : X) : Prop :=
  let y : ℤ := landing g (fun c => top (v (a+c)))
  IsGreatest {z | stops v g a z} y ∧ Result v g a y ∧ (Floor g a y ↔ y = 0) ∧
    ∀ j ∈ footprint g, Below v g a y (a+j) ↔
      0 < top (v (a+j)) ∧ y + bottom g j = (top (v (a+j)) : ℤ)

/-- L:landing, including the line used by L:graphical. False denotes S,
true denotes E. The last two identities specialize to the single cell. -/
def LandingLaw : Prop :=
  (∀ g : Mark, ∀ (v : ℤ → Column) (a : ℤ), Highest v g a) ∧
  (∀ g : Mark, ∀ L : ℕ, 3 ≤ L → width g < L →
    ∀ (v : ZMod L → Column) (a : ZMod L), Highest v g a) ∧
  (∀ p : Shape, ∀ h, landing (p, false) h ≤ landing (p, true) h) ∧
  (∀ g : Mark, landing g 0 = 0) ∧
  ∀ h : Profile ℕ, raise (19, false) 0 h = h 0 + 1 ∧
    raise (19, true) 0 h = max (h 0 + 1) (max (h (-1)) (h 1))

end TetrominoDeposition.Landing

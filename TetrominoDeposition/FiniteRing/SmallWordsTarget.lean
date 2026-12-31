/-
Le Chen. The common word conditions and L:small-words. Book, Chapter 7. Statement only.
-/
module

public import TetrominoDeposition.FiniteRing.FullGainTarget
public import TetrominoDeposition.LineVariance.LineModelTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.FiniteRing

open Graphical TetrominoDeposition.Ring

/-- Inclusive integer interval, each residue counted once. -/
def band (L : ℕ) (lo hi : ℤ) : Finset (ZMod L) :=
  (Finset.Icc lo hi).image (fun j : ℤ => (j : ZMod L))

variable {L : ℕ}

/-- The contact tests and the footprint. Unchanged rows do not count. -/
def touches (a : Letter L) (x : ZMod L) : Prop :=
  ∃ j : ℤ, (j ∈ readers a.2 ∨ j ∈ footprint a.2) ∧ a.1 + j = x

/-- Separation from every exterior anchor carrying the specified mark. -/
def isolatedFrom (fast slow : List (Letter L)) (P : Finset (ZMod L)) (g : Mark) : Prop :=
  ∀ z : ZMod L, z ∉ P → ∀ a ∈ fast ++ slow, ∀ x, touches a x → ¬ touches (z, g) x

/-- Common multiset of marks, the two regions and E:word-order.
Exterior separation is stated separately for each mark. -/
def WordPair (fast slow : List (Letter L)) (S P : Finset (ZMod L)) : Prop :=
  1 ≤ fast.length ∧ fast.length = slow.length ∧
  (fast.map Prod.snd).Perm (slow.map Prod.snd) ∧
  0 ∈ S ∧ (∀ a ∈ slow, ∀ j ∈ footprint a.2, a.1 + j ∈ S) ∧
  (∃ lo hi : ℤ, lo ≤ hi ∧ hi - lo + 1 ≤ 20 ∧ P = band L lo hi) ∧
  (∀ a ∈ fast ++ slow, a.1 ∈ P) ∧
  ∀ f : Surface L, f ≤ run slow f ∧ run slow f ≤ run fast f ∧
    ∀ x ∈ S, run slow f x + 1 ≤ run fast f x

/-- L:small-words. The least positive mass is that of an entire mark,
including its contact rule. -/
def SmallWords : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ],
    Admissible L μ → L ≤ 9 → 0 < interactionMass μ → ¬ ExceptionalJar L μ →
      ∃ fast slow : List (Letter L),
        WordPair fast slow Finset.univ Finset.univ ∧
        (∀ g, isolatedFrom fast slow Finset.univ g) ∧ fast.length ≤ 146 ∧
        ∀ a ∈ fast ++ slow, 0 < μ.real {a.2} ∧ LineVariance.leastMass μ ≤ μ.real {a.2}

end TetrominoDeposition.FiniteRing

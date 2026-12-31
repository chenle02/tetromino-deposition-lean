/-
Le Chen. Deterministic dyadic bound on all confined subpaths. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Confined.Route

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring

open Graphical Confined

namespace Box

/-- Grid points of the j-th subdivision of the physical window (s,t]. -/
def grid (s t : Time) (j i : ℕ) : Time :=
  s + (i : Time) * ((t - s) / 2 ^ j)

/-- Read the chosen time set w backwards. First use the part strictly
above a, then the optional launch at a. A single launch can have zero
duration. Both pieces include their two endpoint sites. -/
def segment (n : Counts) (m : Cell.Bits) (a : Time) (w : Set Time)
    (x y q : ℤ) (V : Set ℤ) : Prop :=
  ∃ (z r p : ℤ) (U W : Set ℤ),
    traceLine n m a (w ∩ Ioi a) x z r U ∧
    traceLine n m a (w ∩ {a}) z y p W ∧ q = r + p ∧ V = U ∪ W

/-- An allowance E after centring and charging the displacement at rate d. -/
def bound (v d E : ℝ) (a b : Time) (x y q : ℤ) : Prop :=
  (q : ℝ) - v * ((b : ℝ) - a) ≤ E - d * |(x : ℝ) - y|

end Box

/-- Deterministic part of L:rc-box. The finite dyadic tests imply a
simultaneous bound with two allowances per level and at most two finest
mesh lengths of extra centring. The outer window excludes s. Within it
either face of a launch can be used at each end of a subpath. -/
def DyadicBox : Prop :=
  ∀ (n : Counts) (m : Cell.Bits), regular n →
    (∀ (a b : Time) (x y q : ℤ) (V : Set ℤ),
      Box.segment n m a (Ioc a b) x y q V ↔ traceLine n m a (Ioc a b) x y q V) ∧
    ∀ (s t : Time), s ≤ t → ∀ (J : Set ℤ) (k : ℕ) (v d : ℝ) (E : ℕ → ℝ),
      0 ≤ v → 0 ≤ d → (∀ j ≤ k, 0 ≤ E j) →
      (∀ j ≤ k, ∀ i < 2^j,
        let a := Box.grid s t j i
        let b := Box.grid s t j (i+1)
        ∀ (x y q : ℤ) (V : Set ℤ), V ⊆ J → traceLine n m a (Ioc a b) x y q V →
          Box.bound v d (E j) a b x y q) →
      ∀ (a b : Time), s ≤ a → a ≤ b → b ≤ t →
      ∀ w : Set Time, Ioo a b ⊆ w → w ⊆ Icc a b → w ⊆ Ioc s t →
      ∀ (x y q : ℤ) (V : Set ℤ), V ⊆ J → Box.segment n m a w x y q V →
        Box.bound v d (2 * (∑ j ∈ Finset.range (k+1), E j) +
          2 * v * (((t - s) / 2^k : Time) : ℝ)) a b x y q

end TetrominoDeposition.Ring

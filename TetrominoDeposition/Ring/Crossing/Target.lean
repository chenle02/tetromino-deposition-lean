/-
Le Chen. Crossing between the two arcs (row 4, unit 4E): a deterministic priced path that
misses one arc, given the two exterior bounds. Book, Chapter 17 ("Crossing between the arcs"
in the proof of L:rc-gain).
-/
module

public import TetrominoDeposition.Ring.ConditionalLocal.Target
public import TetrominoDeposition.Ring.DyadicBox.Target
public import TetrominoDeposition.Ring.PairTarget
public import Mathlib.Data.ZMod.ValMinAbs

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring

open Graphical Confined

namespace Crossing

/-- Integer lifts within cyclic distance ⌊L/16⌋ of k·L on the double ring
of 2L sites: I₀ for k = 0 and I₁ = I₀ + L for k = 1. -/
def arc (L : ℕ) (k : ℤ) : Set ℤ :=
  {x | |ZMod.valMinAbs ((x - k * L : ℤ) : ZMod (2*L))| ≤ ((L/16 : ℕ) : ℤ)}

/-- Integer lifts outside both arcs. -/
def exterior (L : ℕ) : Set ℤ := {x | x ∉ arc L 0 ∧ x ∉ arc L 1}

/-- The marked lifts ⌊L/4⌋, ⌊3L/4⌋ and their translates by L. -/
def marked (L : ℕ) : Set ℤ :=
  {((L/4 : ℕ) : ℤ), ((3*L/4 : ℕ) : ℤ), ((L/4 : ℕ) : ℤ) + L, ((3*L/4 : ℕ) : ℤ) + L}

/-- A chronological family of one-cell prefixes on [0,r], starting empty,
with every index through the full length attained at a cut. -/
def Chronological {L : ℕ} (r : Time) (w : Time → List (Letter (2*L))) : Prop :=
  w 0 = [] ∧ (∀ a b : Time, a ≤ b → b ≤ r → w a <+: w b) ∧
  (∀ a ∈ w r, isCell a.2) ∧
  ∀ i ≤ (w r).length, ∃ a : Time, a ≤ r ∧ Returns.cut w a i

/-- The letters between two ordered cuts. -/
def piece {L : ℕ} (w : Time → List (Letter (2*L))) (b : Time) (i j : ℕ) :
    List (Letter (2*L)) :=
  ((w b).take j).drop i

end Crossing

open Crossing

/-- 4E · Crossing. If the full word wins at level v·r + s with prices in
[−P,0], then some full trace on the same word beats that level and every
visit misses one arc. Hypotheses: the box bound for exterior traces between
cuts (rate 1/(4B), allowance E), exterior returns at the four marked lifts
on every cut interval (allowance F), and L/(12B) ≥ 4P + 4F + E. -/
def CrossingStatement : Prop :=
  ∀ (L : ℕ), 6 ≤ L → ∀ (B P E F v s : ℝ), 0 < B → 0 ≤ P → 0 ≤ E → 0 ≤ F → s ≤ 0 →
    (L : ℝ) / (12 * B) ≥ 4 * P + 4 * F + E →
    ∀ (f g : Surface (2*L)), (∀ z, f z ∈ Icc (-P) 0) → (∀ z, g z ∈ Icc (-P) 0) →
    ∀ (r : Time) (w : Time → List (Letter (2*L))), Chronological r w →
      (∀ a b : Time, a ≤ b → b ≤ r → ∀ i j : ℕ, i ≤ j →
        Returns.cut w a i → Returns.cut w b j →
        ∀ (x y q : ℤ) (V : Set ℤ), V ⊆ exterior L → traceRing (piece w b i j) x y q V →
          Box.bound v (1 / (4 * B)) E a b x y q) →
      (∀ z ∈ marked L, Returns.onWord 0 r z (exterior L) v F w) →
      wins none f g (v * r + s) (w r) →
      ∃ (x y q : ℤ) (V : Set ℤ), traceRing (w r) x y q V ∧
        v * r + s < f x + (q : ℝ) + g y ∧
        (Disjoint V (arc L 0) ∨ Disjoint V (arc L 1))

end TetrominoDeposition.Ring

/-
Le Chen. P:sh-chord. Book, Chapter 20. Exchange and reflection in physical coordinates on
the line.
-/
module

public import TetrominoDeposition.Sh.ChordTarget

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.Mirror

open Graphical Landing

/-- Flat score on the physical interval (0,t]. -/
def flat (n : Counts) (b : Marks) (t : Time) (z : ℤ) : ℝ :=
  Cell.lineScore n b z (Cell.initialWindow t) .output 0

/-- K3a, E:sh-chord-11. A path from x to y crosses a flat winner from r to z.
The passage from x to z is finite and loses at most the flat score difference. -/
def FlatExchange : Prop :=
  ∀ n : Counts, good n → ∀ (b : Marks) (t : Time) (x y r z q p : ℤ),
    Cell.passage n b 0 t x y = ↑q →
    Cell.passage n b 0 t r z = ↑p → (p : ℝ) = flat n b t z →
    ((z ≤ y ∧ x ≤ r) ∨ (y ≤ z ∧ r ≤ x)) →
    ∃ q' : ℤ, Cell.passage n b 0 t x z = ↑q' ∧
      (q : ℝ) + flat n b t z - flat n b t y ≤ (q' : ℝ)

/-- The catalogue pairs (2,3), (4,5), (6,9), (7,8), (11,13), (12,14), (16,18)
are exchanged. All remaining shapes and both contact rules are fixed. -/
def mark (g : Mark) : Mark :=
  let p : Shape := match g.1.val with
    | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 9 | 9 => 6 | 7 => 8 | 8 => 7
    | 11 => 13 | 13 => 11 | 12 => 14 | 14 => 12 | 16 => 18 | 18 => 16
    | _ => g.1
  (p, g.2)

/-- The new left anchor under reflection about zero. -/
def anchor (a : ℤ) (g : Mark) : ℤ := -a - (width g : ℤ) + 1

/-- The physical count of launches with mark g at a through time t. -/
def count (n : Counts) (b : Marks) (a : ℤ) (g : Mark) (t : Time) : ℕ :=
  ((Finset.range (n a t)).filter fun i => b (a,i) = g).card

/-- K3b. Geometry and joint law of all marked counts. The reflected realization
is indexed here by the original anchor and mark. -/
def ClockReflection.{w} : Prop :=
  (∀ g : Mark, mark (mark g) = g ∧ (mark g).2 = g.2 ∧ width (mark g) = width g ∧
    piece (mark g).1 = (piece g.1).image (fun z => ((width g : ℤ) - 1 - z.1, z.2))) ∧
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], chordClock (μ.map mark) = chordClock μ ∧
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
    ∀ (Ω' : Type w) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts) (B' : Ω' → Marks), Inputs (μ.map mark) P' N' B' →
      IdentDistrib (fun ω => count (N ω) (B ω))
        (fun ω a g => count (N' ω) (B' ω) (anchor a g) (mark g)) P P'

/-- K3c, L:tilt-dependence. Reflecting the marked clocks reverses both tilt
and site. This gives the speed identity in physical units. -/
def ScoresFromReflection.{w} : Prop :=
  ClockReflection.{w} →
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
    ∀ (Ω' : Type w) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts) (B' : Ω' → Marks), Inputs (μ.map mark) P' N' B' →
    ∀ u : ℝ, Cell.velocity P' N' B' u = Cell.velocity P N B (-u) ∧
      ∀ (t : Time) (y : ℤ), IdentDistrib (Cell.scoreFromZero N' B' .output u y t)
        (Cell.scoreFromZero N B .output (-u) (-y) t) P' P

end TetrominoDeposition.Sh.Mirror

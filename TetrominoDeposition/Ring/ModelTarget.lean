/-
Le Chen. Ring model and clocks for T:rc-powers. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Landing.Target
public import TetrominoDeposition.Graphical.Selection
public import TetrominoDeposition.Cell.CellTiltTarget
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

abbrev Letter (L : ℕ) := ZMod L × Mark
abbrev Surface (L : ℕ) := ZMod L → ℝ

variable {L : ℕ}

def Admissible (L : ℕ) (μ : Measure Mark) : Prop :=
  3 ≤ L ∧ ∀ g, μ {g} ≠ 0 → Landing.width g < L

def Fits (w : List (Letter L)) := ∀ a ∈ w, Landing.width a.2 < L

/-- A simultaneous update, retaining both exterior offsets even if they coincide
on the ring. An uncovered site reads its old value. -/
def launch (h : Surface L) (a : Letter L) (x : ZMod L) : ℝ :=
  Graphical.pick (fun j : ℤ => j ∈ footprint a.2 ∧ a.1 + j = x)
    (fun j => Cell.realStep a.2 j (fun c => h (a.1 + c))) (h x)

def run (w : List (Letter L)) (h : Surface L) : Surface L := w.foldl launch h

def rotate (d : ZMod L) (h : Surface L) : Surface L := fun x => h (x + d)
def moveLetter (d : ZMod L) (a : Letter L) : Letter L := (a.1 - d, a.2)

/-- Output lift x to predecessor lift z with integer reward q. -/
def Edge (a : Letter L) (x z q : ℤ) : Prop :=
  (∃ j ∈ footprint a.2, a.1 + j = (x : ZMod L) ∧
    ∃ c ∈ readers a.2, z = x - j + c ∧ q = weight a.2 j c) ∨
  ((∀ j ∈ footprint a.2, a.1 + j ≠ (x : ZMod L)) ∧ z = x ∧ q = 0)

/-- The letters are read latest first. Record the lift immediately before
each letter, including unchanged layers. The terminal input is y. -/
def Walk : List (Letter L) → ℤ → List ℤ → ℤ → ℤ → Prop
  | [], x, zs, y, q => zs = [] ∧ y = x ∧ q = 0
  | a :: w, x, zs, y, q =>
    ∃ z r v, zs = z :: v ∧ Edge a x z r ∧ Walk w z v y (q - r)

def Paths (w : List (Letter L)) (x : ℤ) : Set (List ℤ × ℤ × ℤ) :=
  {p | Walk w.reverse x p.1 p.2.1 p.2.2}

/-- Every word is chronological. The comparison with a free constant d
includes order and, in both directions, the sup distance bound. -/
def WordDynamics (L : ℕ) : Prop :=
  (∀ (a : Letter L), Landing.width a.2 < L → ∀ (h : ZMod L → ℕ) j, j ∈ footprint a.2 →
    launch (fun x => h x) a (a.1 + j) = raise a.2 j (fun c => h (a.1 + c))) ∧
  (∀ (a : Letter L) (h : Surface L) (x : ZMod L),
    (∀ j ∈ footprint a.2, a.1 + j ≠ x) → launch h a x = h x) ∧
  (∀ (e : Bool) (a : ZMod L) (h : Surface L),
    launch h (a, Cell.cell e) a =
      if e then max (h a + 1) (max (h (a-1)) (h (a+1))) else h a + 1) ∧
  ∀ w : List (Letter L), Fits w → ∀ h : Surface L,
    h ≤ run w h ∧
    (∀ x, run w 0 x ≤ 4 * (w.length : ℝ)) ∧
    (∀ k : Surface L, ∀ d : ℝ, (∀ x, h x ≤ k x + d) → ∀ x, run w h x ≤ run w k x + d) ∧
    (∀ d : ℝ, run w (fun x => h x + d) = fun x => run w h x + d) ∧
    (∀ d, run (w.map (moveLetter d)) (rotate d h) = rotate d (run w h)) ∧
    (∀ v, run (w ++ v) h = run v (run w h)) ∧
    ∀ x : ℤ, (Paths w x).Finite ∧
      IsGreatest ((fun p : List ℤ × ℤ × ℤ => h p.2.1 + (p.2.2 : ℝ)) '' Paths w x)
        (run w h x)

variable [NeZero L]

def mean (h : Surface L) := (∑ x, h x) / (L : ℝ)
def widthSq (h : Surface L) := (∑ x, (h x - mean h)^2) / (L : ℝ)

def height (z : ℕ → Letter L) (n : ℕ) : Surface L :=
  run ((List.range n).map z) 0

def letterLaw (L : ℕ) [NeZero L] (μ : Measure Mark) : Measure (Letter L) :=
  (uniformOn (univ : Set (ZMod L))).prod μ

abbrev SiteCounts (L : ℕ) := ZMod L → Time → ℕ

/-- Restrict the independent site clocks to representatives 0 through L−1. -/
def sites (L : ℕ) (n : Counts) : SiteCounts L := fun i => n i.val
def total (n : SiteCounts L) (t : Time) := ∑ i, n i t

variable {Ω : Type*} [MeasurableSpace Ω]

def IID {E : Type} [MeasurableSpace E] (P : Measure Ω) (ν : Measure E)
    (Z : Ω → ℕ → E) : Prop :=
  Measurable Z ∧ iIndepFun (fun k ω => Z ω k) P ∧ ∀ k, HasLaw (fun ω => Z ω k) ν P

def Statistics (P : Measure Ω) (H : Ω → Surface L) : Prop :=
  Measurable H ∧ (∀ d, IdentDistrib (rotate d ∘ H) H P P) ∧
  (∀ x, MemLp (fun ω => H ω x) 2 P) ∧ MemLp (mean ∘ H) 2 P ∧
  Integrable (widthSq ∘ H) P ∧
  variance (fun ω => H ω 0) P = (∫ ω, widthSq (H ω) ∂P) + variance (mean ∘ H) P

/-- The total count path is independent of the entire ordered letter stream.
The joint mass identity expresses conditioning without dividing by a null mass. -/
def ClockLaw (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts)
    (B : Ω → Marks) (A : SiteCounts L → ℕ → ZMod L) : Prop :=
  let C := sites L ∘ N
  let K := total ∘ C
  let Z := fun ω k => (A (C ω) k, B ω (0,k))
  iIndepFun (fun i ω => C ω i) P ∧
  (∀ᵐ ω ∂P, regular (N ω) ∧ ∀ t i,
    C ω i t = ((Finset.range (K ω t)).filter fun k => A (C ω) k = i).card) ∧
  Measurable K ∧ HasIndepIncrements (fun t ω => K ω t) P ∧
  (∀ s t, s ≤ t → HasLaw (fun ω => K ω t - K ω s) (poissonMeasure (L * (t-s))) P) ∧
  IID P (letterLaw L μ) Z ∧ IndepFun K Z P ∧
  ∀ t : Time, HasLaw (fun ω => K ω t) (poissonMeasure (L * t)) P ∧
    (∀ (n : ℕ) (D : Set (Fin n → Letter L)),
      P {ω | K ω t = n ∧ (fun j : Fin n => Z ω j.val) ∈ D} =
        poissonMeasure (L * t) {n} * (Measure.pi fun _ : Fin n => letterLaw L μ) D) ∧
    Statistics P (fun ω => height (Z ω) (K ω t))

/-- A single site reader works for every jar and input space. Row zero of
the independent mark array supplies marks in chronological order. -/
def ModelAndClocks.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L], 3 ≤ L → WordDynamics L ∧
    (∀ α : unitInterval, Admissible L (Cell.cellLaw α)) ∧
    ∃ A : SiteCounts L → ℕ → ZMod L, Measurable A ∧
      ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
        Realizable.{u} μ ∧
        ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P],
          (∀ Z, IID P (letterLaw L μ) Z → ∀ n, Statistics P (fun ω => height (Z ω) n)) ∧
          ∀ N B, Inputs μ P N B → ClockLaw μ P N B A

end TetrominoDeposition.Ring

/-
Le Chen. Two-sided shells and the records read by a test. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.ReaderTarget
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (Tag RecordZ AxisZ Copies Horizon)
open Graphical (Time)

/-- Index j stands for the dyadic 2^j, including j = 0. -/
def radius (j : ℕ) : ℝ := 2 ^ j

/-- Physical space scale. In particular, cylinder widths use the true
scale even when the time is small. -/
def width (B : ℝ → ℝ) (s : ℝ) : ℝ := (B s)^2

def cylinder (B : ℝ → ℝ) (D : ℝ) (j : ℕ) : Horizon :=
  fun p => if |(p.1 : ℝ)| ≤ D * width B (radius j) then (radius j).toNNReal else 0

def assign (B : ℝ → ℝ) (D : ℝ) (L : List ℕ) : Copies → Copies :=
  Cell.assignment (L.map (cylinder B D))

def side {A : Type} (i : Bool) (z : A × A) : A := if i then z.1 else z.2

/-- The sign true is positive backward time. On each half, 0 denotes
the central unit interval, and k+1 the interval at distance 2^k. -/
abbrev Band := Bool × ℕ

def level (I : Band) : ℕ := I.2 - 1
def span (I : Band) : ℝ := radius (level I)
def inner (I : Band) : ℝ := if I.2 = 0 then 0 else span I
def outer (I : Band) : ℝ := inner I + span I
def left (I : Band) : ℝ := if I.1 then inner I else -outer I
def right (I : Band) : ℝ := if I.1 then outer I else -inner I

/-- Read increments in (inner,outer], in elapsed time away from zero.
Endpoint conventions are deterministic on the signed arrays. -/
def crop (I : Band) (x : RecordZ) : RecordZ :=
  fun p t => x p ((inner I).toNNReal + min t (span I).toNNReal) - x p (inner I).toNNReal

def readBand (I : Band) (z : Copies) : RecordZ × RecordZ :=
  (crop I (side I.1 z.1), crop I (side I.1 z.2))

/-- A local reader is a function of the two restrictions. The argument
D comes before Z, the size n, and the choice of an exceptional fraction. -/
abbrev Readers := ℝ → Band → ℕ → RecordZ × RecordZ → ℝ

def value (U : Readers) (D : ℝ) (I : Band) (j : ℕ) (z : Copies) : ℝ :=
  U D I j (readBand I z)

def allowance (ρ Z : ℝ) (I : Band) (j : ℕ) : ℝ :=
  Z * (max (span I / radius j) (radius j / span I)) ^ ρ

def test (U : Readers) (ρ Z D : ℝ) (I : Band) (j : ℕ) : Set Copies :=
  {z | value U D I j z ≤ allowance ρ Z I j}

def good (U : Readers) (ρ Z D : ℝ) (j : ℕ) : Set Copies :=
  {z | ∀ I, z ∈ test U ρ Z D I j}

/-- The two factors used in the ordered comparison. The dividing face h*r is dyadic there. -/
def inside (U : Readers) (ρ Z D h : ℝ) (j : ℕ) : Set Copies :=
  {z | ∀ I, outer I ≤ h * radius j → z ∈ test U ρ Z D I j}

def outside (U : Readers) (ρ Z D h : ℝ) (j : ℕ) : Set Copies :=
  {z | ∀ I, h * radius j < outer I → z ∈ test U ρ Z D I j}

end TetrominoDeposition.Shells.Variables

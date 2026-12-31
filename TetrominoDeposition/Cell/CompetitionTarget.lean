/-
Le Chen. Two competing backward searches, in physical units. Book, Chapters 13, 14 and 15. As
credited in Chapter 13, the comparison of competing sources was suggested by the Hexagon preprint on
planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.PassageTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

abbrev Value := WithBot ℝ
abbrev Board := ℤ → Value
abbrev Launch := Option ℤ × Bool

/-- A backward launch. A stay earns one. A sticky launch also offers
the old score to both neighbours. An unreachable score is bottom. -/
def spread (Z : Board) (i : ℤ) (e : Bool) : Board := fun j =>
  if j = i then Z i + 1
  else if e = true ∧ (j = i-1 ∨ j = i+1) then max (Z j) (Z i)
  else Z j

structure Pair where
  left : Board
  right : Board

def start (n : ℤ) (a : ℝ) : Pair :=
  ⟨fun j => if j = 0 then 0 else ⊥,fun j => if j = n then (a : Value) else ⊥⟩

def score (Y : Pair) : Board := fun j => max (Y.left j) (Y.right j)

def act (Y : Pair) (i : ℤ) (e : Bool) : Pair :=
  ⟨spread Y.left i e,spread Y.right i e⟩

/-- Finite ties belong to the left. Empty sites have the colour
specified by the cut. -/
def Ordered (Y : Pair) (k : ℤ) : Prop :=
  (∀ j ≤ k, Y.right j ≤ Y.left j) ∧
  ∀ j > k, Y.left j = ⊥ ∨ Y.left j < Y.right j

def nextCut (Z : Board) (k i : ℤ) (e : Bool) :=
  if e = true ∧ i = k ∧ Z k ≠ ⊥ ∧ Z (k+1) ≤ Z k then k+1
  else if e = true ∧ i = k+1 ∧ Z k < Z (k+1) then k-1
  else k

/-- The extra label is none. Ordinary sites above the cut shift right. -/
def imageSite (k i : ℤ) : ℤ := if i ≤ k then i else i+1

def assign (k : ℤ) : Option ℤ → ℤ
  | none => k+1
  | some i => imageSite k i

def insertValue (Z : Board) (k : ℤ) (q : Value) : Board := fun j =>
  if j ≤ k then Z j else if j = k+1 then q else Z (j-1)

/-- Compare inserting a vacant site before and after one launch.
The only possible additional entry is the smaller boundary score. -/
def residual (Z : Board) (k i : ℤ) (e : Bool) : Value :=
  if e = true ∧ (i = k ∨ i = k+1) then min (Z k) (Z (k+1)) else ⊥

structure Race where
  original : Pair
  enlarged : Pair
  cut : ℤ

def beginRace (n : ℤ) (a : ℝ) : Race := ⟨start n a,start (n+1) a,0⟩

def send (p : Race) (z : Launch) : Race :=
  let Y := act p.enlarged (assign p.cut z.1) z.2
  match z.1 with
  | none => ⟨p.original,Y,p.cut⟩
  | some i => ⟨act p.original i z.2,Y,nextCut (score p.original) p.cut i z.2⟩

/-- For the shifted source subtract u from its price in the enlarged
search. Its extra terminal reward then cancels that correction. -/
def Dominates (p : Race) : Prop :=
  Ordered p.original p.cut ∧
  (∀ j ≤ p.cut, p.original.left j ≤ p.enlarged.left j) ∧
  (∀ j > p.cut, p.original.right j ≤ p.enlarged.right (j+1)) ∧
  ∀ (u : ℝ) (j : ℤ),
    let i := imageSite p.cut j
    score p.original j + ((u*j : ℝ) : Value) ≤
      max (p.enlarged.left i + ((u*i : ℝ) : Value))
        (p.enlarged.right i + ((u*i-u : ℝ) : Value))

end Competition

open Competition

/-- The deterministic comparison on finite lists, including every
prefix. A list is in order of increasing backward age. No stochastic
law of the reassigned launches is asserted here. -/
def WordCompetition : Prop :=
  (∀ k : ℤ, Bijective (assign k)) ∧
  (∀ (Z : Board) (k : ℤ) (e : Bool),
    spread (insertValue Z k ⊥) (k+1) e = insertValue Z k ⊥) ∧
  (∀ (Z : Board) (k i : ℤ) (e : Bool),
    spread (insertValue Z k ⊥) (imageSite k i) e =
      insertValue (spread Z i e) (nextCut Z k i e) (residual Z k i e)) ∧
  ∀ (n : ℤ), 1 ≤ n → ∀ (a : ℝ) (w : List Launch),
    Dominates (w.foldl send (beginRace n a))

end TetrominoDeposition.Cell

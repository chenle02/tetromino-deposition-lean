/-
Le Chen. Statement only. Two competing backward searches when a stay
earns 1 and a move earns ρ. The square anchors have ρ = 1. Book, Chapter 20, with the cut of
L:power-log (Chapter 14). The one-cell case ρ = 0 is Cell.WordCompetition and Cell.WordDuality. As
credited in Chapter 13, the comparison of competing sources was suggested by the Hexagon preprint on
planar first-passage percolation contributed by Scott Armstrong.
-/
module
public import TetrominoDeposition.Sh.PathTarget
public import TetrominoDeposition.Cell.CompetitionTarget
public import TetrominoDeposition.Cell.WordDualityTarget
@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Sh

open Graphical Cell
open Cell.Competition (Value Board Pair Race Launch Letter assign imageSite insertValue
  beginRace Dominates source evaluates schedule letters columns)

namespace MoveSearch

/-- One ring read backwards. A stay earns one. A sticky ring also
offers the old score plus ρ to both neighbours. -/
def spread (ρ : ℝ) (Z : Board) (i : ℤ) (e : Bool) : Board := fun j =>
  if j = i then Z i + 1
  else if e = true ∧ (j = i-1 ∨ j = i+1) then max (Z j) (Z i + (ρ : Value))
  else Z j

/-- The same ring read forwards on a real profile. -/
def readRow (ρ : ℝ) (z : Letter) (h : Profile ℝ) : Profile ℝ := fun j =>
  if j = z.1 then
    if z.2 then max (h j + 1) (max (h (j-1) + ρ) (h (j+1) + ρ)) else h j + 1
  else h j

def search (ρ : ℝ) (y : ℤ) (a : ℝ) (w : List Letter) : Board :=
  w.foldl (fun Z z => spread ρ Z z.1 z.2) (source y a)

def act (ρ : ℝ) (Y : Pair) (i : ℤ) (e : Bool) : Pair :=
  ⟨spread ρ Y.left i e, spread ρ Y.right i e⟩

/-- The last site of the left colour after a ring at i. Only a site
next to the cut can change colour. Finite ties go to the left. -/
def nextCut (ρ : ℝ) (Z : Board) (k i : ℤ) (e : Bool) : ℤ :=
  if e = true ∧ i = k ∧ Z k ≠ ⊥ ∧ Z (k+1) ≤ Z k + (ρ : Value) then k+1
  else if e = true ∧ i = k+1 ∧ Z k < Z (k+1) + (ρ : Value) then k-1
  else k

/-- The value left at the vacancy by a ring next to the cut. It is
the smaller of the two scores that compete for the other site. -/
def residual (ρ : ℝ) (Z : Board) (k i : ℤ) (e : Bool) : Value :=
  if e = true ∧ i = k then min (Z k + (ρ : Value)) (Z (k+1))
  else if e = true ∧ i = k+1 then min (Z k) (Z (k+1) + (ρ : Value))
  else ⊥

/-- An extra ring acts at the vacancy of the enlarged system only. An
ordinary ring acts at its site and at the image of that site. -/
def send (ρ : ℝ) (p : Race) (z : Launch) : Race :=
  let Y := act ρ p.enlarged (assign p.cut z.1) z.2
  match z.1 with
  | none => ⟨p.original, Y, p.cut⟩
  | some i => ⟨act ρ p.original i z.2, Y, nextCut ρ (Cell.Competition.score p.original) p.cut i z.2⟩

end MoveSearch

open MoveSearch

/-- Finite words, every move reward and every real price. The list is
in order of increasing backward age. Prefixes are lists, so the
conclusion holds after every ring. -/
def MoveCompetition : Prop :=
  ∀ ρ : ℝ,
    (∀ (Z : Board) (k : ℤ) (e : Bool),
      spread ρ (insertValue Z k ⊥) (k+1) e = insertValue Z k ⊥) ∧
    (∀ (Z : Board) (k i : ℤ) (e : Bool),
      spread ρ (insertValue Z k ⊥) (imageSite k i) e =
        insertValue (spread ρ Z i e) (nextCut ρ Z k i e) (residual ρ Z k i e)) ∧
    ∀ n : ℤ, 1 ≤ n → ∀ (a : ℝ) (w : List Launch),
      Dominates (w.foldl (send ρ) (beginRace n a))

/-- A backward search with a terminal reward h gives the forward value
at its source. On good clocks the finite word is the solution with the
other columns turned off, and each output is exact for large boxes. -/
def MoveDuality : Prop :=
  (∀ (ρ : ℝ) (w : List Letter) (y : ℤ) (a : ℝ) (h : Profile ℝ),
    evaluates (search ρ y a w) h (a + w.foldr (readRow ρ) h y)) ∧
  ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ n : Counts, good n → ∀ s t : Time, s ≤ t →
    (∀ (Λ : Finset ℤ) (J : List Key), schedule n Λ s t J → ∀ (B : Bits) (h : Profile ℝ),
      (letters B J).foldr (readRow ρ) h = run ρ (columns n Λ) B s h t) ∧
    ∀ y : ℤ, ∀ᶠ Λ : Finset ℤ in atTop, ∀ J, schedule n Λ s t J →
      ∀ (B : Bits) (h : Profile ℝ) (a : ℝ),
        evaluates (search ρ y a (letters B J)) h (a + run ρ n B s h t y)

/-- At ρ = 0 all the definitions are those of the one-cell model. -/
def MoveRecovery : Prop :=
  spread 0 = Cell.Competition.spread ∧ readRow 0 = Cell.Competition.readRow ∧
  search 0 = Cell.Competition.search ∧ act 0 = Cell.Competition.act ∧
  nextCut 0 = Cell.Competition.nextCut ∧ residual 0 = Cell.Competition.residual ∧
  send 0 = Cell.Competition.send

/-- **L3 of the first inequality in E1.** -/
def AnchorSearch : Prop := MoveCompetition ∧ MoveDuality ∧ MoveRecovery

end TetrominoDeposition.Sh

/-
Le Chen. Parent choices on the line, path order and coalescence. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.WordValue
public import TetrominoDeposition.Cell.RealMaximum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- At every launch, fix a single predecessor offset for all paths.
The key uses the site and the count strictly before the launch. -/
abbrev Parents := ℤ × ℕ → ℤ

def Legal (b : Bits) (C : Parents) := ∀ i, C i ∈ readers (cell (b i))

/-- Read the offsets in decreasing time order, including every stay.
Keeping a set of times lets us cut on either side of a launch. -/
def follows (n : Counts) (C : Parents) : Set Time → ℤ → List ℤ → Prop
  | w, y, [] => ∀ u ∈ w, ¬ring n y u
  | w, y, c::cs => ∃ u ∈ w, ring n y u ∧ (∀ v ∈ w, ring n y v → v ≤ u) ∧
      c = C (y,leftLim (n y) u) ∧ follows n C (w ∩ Iio u) (y+c) cs

/-- Offsets, earlier site and integer reward. The empty fallback is
irrelevant on good counts for bounded sets of times and legal parents. -/
def selected (n : Counts) (C : Parents) (w : Set Time) (y : ℤ) : List ℤ × ℤ × ℤ := by
  classical
  exact wordValue y (if h : ∃ l, follows n C w y l then h.choose else [])

/-- For any common legal rule, paths preserve order and have identical
continuations once they meet. The rule need not be optimal. -/
def ParentPaths : Prop :=
  ∀ n : Counts, good n → ∀ (b : Bits) (C : Parents), Legal b C →
    let P := selected n C
    ∀ w : Set Time, BddAbove w →
      (∀ y l, follows n C w y l ↔ l = (P w y).1) ∧
      (∀ s : Time, (∀ u ∈ w, s < u ∧ Ioo s u ⊆ w) → ∀ y : ℤ,
        let p := P w y
        Route n (marks b) s y w p.1 p.2.1 p.2.2) ∧
      Monotone (fun y => (P w y).2.1) ∧
      (∀ D : Parents, Legal b D → C ≤ D → ∀ x y : ℤ, x ≤ y →
        (P w x).2.1 ≤ (selected n D w y).2.1) ∧
      ∀ a d : Set Time, w = a ∪ d → (∀ u ∈ a, ∀ v ∈ d, u < v) → ∀ y : ℤ,
        let p := P w y
        let l := P d y
        let e := P a l.2.1
        p.1 = l.1 ++ e.1 ∧ p.2.1 = e.2.1 ∧ p.2.2 = e.2.2 + l.2.2

/-- At a sticky launch a stay earns one and a move earns zero.
With stayFirst, take a stay whenever it attains the maximum. Then
prefer the indicated neighbour. Otherwise take the extreme maximizer
in the indicated direction, including the stay in the comparison. -/
def bestMove (sticky stayFirst right : Bool) (v : Profile ℝ) : ℤ :=
  if sticky then
    let i : ℤ := if right then 1 else -1
    let a := v 0 + 1
    if stayFirst = true ∧ v i ≤ a ∧ v (-i) ≤ a then 0
    else if a ≤ v i ∧ v (-i) ≤ v i then i
    else if v (-i) ≤ a then 0 else -i
  else 0

/-- Use the profile strictly before the launch. Only indices of actual
launches in (s,T] matter. All outputs use the same priority bits. -/
def bestParents (n : Counts) (b : Bits) (s T : Time) (h : Profile ℝ)
    (stayFirst : Bool) (right : Bits) : Parents :=
  fun p => bestMove (b p) stayFirst (right p)
    (fun c => leftLim (fun t => flow realStep n (marks b) s h t (p.1+c))
      (arrival n p.1 T p.2))

/-- The chosen path maximizes reward plus the profile at the lower cut
on every subinterval. Constant directional priorities without a stay
preference select the extreme earlier sites of all winners. -/
def ParentSelection : Prop :=
  ParentPaths ∧
  ∀ n : Counts, good n → ∀ (b : Bits) (s T : Time) (h : Profile ℝ)
    (stayFirst : Bool) (right : Bits),
    let C := bestParents n b s T h stayFirst right
    Legal b C ∧
    ∀ r t : Time, s ≤ r → r ≤ t → t ≤ T →
    ∀ w : Set Time, Ioo r t ⊆ w → w ⊆ Ioc r t → ∀ y : ℤ,
      let p := selected n C w y
      let H := flow realStep n (marks b) s h r
      p ∈ paths n (marks b) r y w ∧
      ∀ q ∈ paths n (marks b) r y w,
        offer H q ≤ offer H p ∧
        (offer H q = offer H p → stayFirst = false →
          (right = (fun _ => true) → q.2.1 ≤ p.2.1) ∧
          (right = (fun _ => false) → p.2.1 ≤ q.2.1))

end TetrominoDeposition.Cell

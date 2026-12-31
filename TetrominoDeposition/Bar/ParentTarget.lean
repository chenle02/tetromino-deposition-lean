/-
Le Chen. The selected parent of the upright bar. Statements only. Book, Chapter 20
(P:sh-bar-price): a common priority for ties, and winners of ordered sites that keep their
order. One-cell versions: `ParentPaths`, `ParentSelection` (Cell/ParentTarget.lean).

What is used unchanged. The bar and the cell read the same sites, so `Legal` is the condition
for both. The list and the earlier site of `selected` do not see the reward, so uniqueness of
the list, the order of the earlier sites, the comparison of two rules and the cut of the list
are those of `parentPaths`. In cells a stay earns 4 and a move 3, in the cell 1 and 0; the
difference is 1 in both, so `bestMove` is also the best move of the bar. What is new: the
reward along the list, and the profile that the rule reads.
-/
module

public import TetrominoDeposition.Bar.PriceDefs
public import TetrominoDeposition.Cell.ParentTarget

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Bar

open Graphical Cell

/-- The path of a legal rule, with the reward of the bar: 3 for each step and 1 more for each
stay. -/
def barSelected (n : Counts) (C : Parents) (w : Set Time) (y : ℤ) : List ℤ × ℤ × ℤ :=
  let p := selected n C w y
  (p.1, p.2.1, 3 * (p.1.length : ℤ) + (p.1.count 0 : ℤ))

/-- The path of any legal rule is a route of the bar, and its reward adds up over a cut. -/
def BarParentPaths : Prop :=
  ∀ n : Counts, good n → ∀ (b : Bits) (C : Parents), Legal b C →
    let P := barSelected n C
    ∀ w : Set Time, BddAbove w →
      (∀ s : Time, (∀ u ∈ w, s < u ∧ Ioo s u ⊆ w) → ∀ y : ℤ,
        let p := P w y
        Route n (barMarks b) s y w p.1 p.2.1 p.2.2) ∧
      ∀ a d : Set Time, w = a ∪ d → (∀ u ∈ a, ∀ v ∈ d, u < v) → ∀ y : ℤ,
        let p := P w y
        let l := P d y
        let e := P a l.2.1
        p.1 = l.1 ++ e.1 ∧ p.2.1 = e.2.1 ∧ p.2.2 = e.2.2 + l.2.2

/-- The rule of the bar. It reads the profile of the bar strictly before the launch, and all
outputs use the same priority bits. -/
def barParents (n : Counts) (b : Bits) (s T : Time) (h : Profile ℝ)
    (stayFirst : Bool) (right : Bits) : Parents :=
  fun p => bestMove (b p) stayFirst (right p)
    (fun c => leftLim (fun t => flow realStep n (barMarks b) s h t (p.1+c))
      (arrival n p.1 T p.2))

/-- The chosen path has the best reward plus profile at the lower cut, on every subinterval.
With one direction at all launches and no preference for a stay, it ends at the extreme earlier
site of all winners. -/
def BarParentSelection : Prop :=
  ∀ n : Counts, good n → ∀ (b : Bits) (s T : Time) (h : Profile ℝ)
    (stayFirst : Bool) (right : Bits),
    let C := barParents n b s T h stayFirst right
    Legal b C ∧
    ∀ r t : Time, s ≤ r → r ≤ t → t ≤ T →
    ∀ w : Set Time, Ioo r t ⊆ w → w ⊆ Ioc r t → ∀ y : ℤ,
      let p := barSelected n C w y
      let H := flow realStep n (barMarks b) s h r
      p ∈ paths n (barMarks b) r y w ∧
      ∀ q ∈ paths n (barMarks b) r y w,
        offer H q ≤ offer H p ∧
        (offer H q = offer H p → stayFirst = false →
          (right = (fun _ => true) → q.2.1 ≤ p.2.1) ∧
          (right = (fun _ => false) → p.2.1 ≤ q.2.1))

end TetrominoDeposition.Bar

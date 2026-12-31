/-
Le Chen. The rule, the routes and the marks of the upright bar. Statements only. Book, Chapter
20 (S:sh-bar, E:sh-bar-I): a ring at `i` gives column `i` the height max(H(i)+4, H(i-1)+3,
H(i+1)+3). The book divides heights by 4; here one cell is the unit. One-cell versions:
`cell_data`, `cell_rule`, `cover_iff` (Cell/Rule.lean), `cell_fit`, `cell_size`
(Cell/RouteSize.lean), `route_value` (Cell/WordValue.lean), `cell_inputs`
(Cell/OneCellLaw.lean). Bounds for all marks, `route_size` and `full_depth`, are used as they
are. The contact bit is kept: `true` is edge-first, `false` is support, where the bar only
stays. The book's bar has edge-first contact only, the case `true`.
-/
module

public import TetrominoDeposition.Bar.PriceDefs
public import TetrominoDeposition.Cell.CellTiltTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Bar

open Graphical Cell

universe u

/-- One column, one reader for support and three for edge-first; a stay earns 4 and a change of
site earns 3. -/
def BarData : Prop :=
  ∀ e : Bool, footprint ((1, e) : Mark) = {0} ∧
    readers ((1, e) : Mark) = (if e then {-1, 0, 1} else {0}) ∧
    ∀ c ∈ readers ((1, e) : Mark), weight ((1, e) : Mark) 0 c = if c = 0 then 4 else 3

/-- The height of the launch column, the profile read relative to it. -/
def BarRule : Prop :=
  ∀ (e : Bool) (h : Profile ℕ), raise ((1, e) : Mark) 0 h =
    if e then max (h 0 + 4) (max (h (-1) + 3) (h 1 + 3)) else h 0 + 4

/-- A column changes exactly at its own rings. -/
def BarCover : Prop :=
  ∀ (n : Counts) (b : Bits) (a : ℤ) (t : Time), cover n (barMarks b) a t ↔ ring n a t

/-- Every route is included in the search with three readers and one output. -/
def BarFit : Prop := ∀ b : Bits, offsetsFit (barMarks b) {0} {-1, 0, 1}

/-- A route of `k` steps moves at most `k` sites and earns between `3 k` and `4 k`. -/
def BarSize : Prop :=
  ∀ (n : Counts) (b : Bits) (s : Time) (w : Set Time) (cs : List ℤ) (x y q : ℤ),
    Route n (barMarks b) s y w cs x q →
      |x-y| ≤ (cs.length : ℤ) ∧ 3 * (cs.length : ℤ) ≤ q ∧ q ≤ 4 * (cs.length : ℤ)

/-- The list of offsets fixes the start and the reward: 3 for each step and 1 more for each
stay. -/
def BarValue : Prop :=
  ∀ (n : Counts) (b : Bits) (s : Time) (w : Set Time) (cs : List ℤ) (x y q : ℤ),
    Route n (barMarks b) s y w cs x q →
      x = y + cs.sum ∧ q = 3 * (cs.length : ℤ) + (cs.count 0 : ℤ)

/-- The law of one mark, edge-first with probability `α`. -/
def barLaw (α : unitInterval) : Measure Mark := bernoulliMeasure (1, true) (1, false) α

/-- The marks of the bar on a marked clock space are inputs with the law `barLaw α`. -/
def BarInputs : Prop :=
  ∀ (α : unitInterval) (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
      Inputs (barLaw α) P N (barMarks ∘ B)

/-- The marks of T:sh-order: edge-first at every ring, on any clock space. -/
def EdgeInputs : Prop :=
  ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → Counts), Clocks P N →
      Inputs (Measure.dirac ((1, true) : Mark)) P N (fun _ => barMarks fun _ => true)

end TetrominoDeposition.Bar

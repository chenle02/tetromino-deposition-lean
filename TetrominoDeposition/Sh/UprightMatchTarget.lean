/-
Le Chen. T:sh-order, I14. The common definitions of L:sh-i14: four assignments, two
windows, three arrays and the first success event. Book, Chapter 20. Definitions only.
-/
module

public import TetrominoDeposition.Sh.AnchorExchangeTarget
public import TetrominoDeposition.Sh.UprightPositiveCutsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Matching

open Shells
open Exchange (Clock Pairs System)
open Shells.Variables (radius side)
open Windows (Pair arrivals continuations)

/-! ### Two windows and three arrays -/

/-- V₋ on the before face at -hr and V₊ on the after face at hr, |x| ≤ w,
with the region |x| < D/2 between them. A decision at either window is
read by the piece between the windows. -/
def windows (B : Swap.Setting) (j : ℕ) : Pair :=
  let r := radius j
  let sites := {i : ℤ | |(i : ℝ)| ≤ B.w * B.S.W r}
  ⟨before (-(B.h*r)), after (B.h*r), sites, sites,
    {q | |(q.2 : ℝ)| < B.D / 2 * B.S.W r}⟩

/-- Every entry is a finite, attained maximum. One constant serves the
whole window. Missing entries are not allowed, unlike in Windows.Offset. -/
def Shifted (X Y : ℤ → Set ℝ) (I : Set ℤ) : Prop :=
  ∃ c : ℝ, ∀ i ∈ I, ∃ m : ℝ, IsGreatest (X i) m ∧ IsGreatest (Y i) (m + c)

/-- The two ordinary prefix arrays at V₋, offers included, and the
ordinary free suffix array at V₊. Each has its own constant. -/
def Arrays (V : Pair) (s s' : System) : Prop :=
  (∀ J : Bool, Shifted (arrivals s V.a J) (arrivals s' V.a J) V.first) ∧
    Shifted (continuations s V.b) (continuations s' V.b) V.second

/-! ### The weights of one system -/

/-- The full price X at the cut, beside Windows.capped and Windows.meeting.
The offers are multiplied by four and the price integral is divided by 16. -/
def price (s : System) : ℝ :=
  let n := s.counts
  let r := s.rest.toNNReal
  let H := s.hor.toNNReal
  let l := uprightOffers s.list
  (∫ b in Bar.priceSet Bar.move n Bar.edgeMarks r H l s.cut,
    Bar.priceInt Bar.stay Bar.move n Bar.edgeMarks r H l s.cut b) / 16

/-! ### Two experiments

Swap.Trial holds the clock space, the size, the two lists and the geometry.
Its horizon, cap, bulk, coordinates at the cuts and shell tests involve no
payment. Everything below replaces the payments of the square. -/

variable (t : Swap.Trial)

/-- The list k in book units. Its singleton has offer zero. -/
def data (k : Bool) : Cuts.Data := ⟨t.n, t.T.toNNReal, t.B.a, t.lists k⟩

/-- The system of the copy k at its own cut. -/
def original (x : Pairs) (k : Bool) : System :=
  Refill.system (data t k) (Swap.counts (side k x.2)) (side k x.1)

/-- The pair (Xᴸ,Y) in each copy, with Xᴸ in book units and Y a count. -/
def weights : Ordered.Weights Pairs := fun x k =>
  let s := original t x k
  (Windows.capped s t.L, Windows.meeting s)

/-- Assignment (k,l) at C_r. The list, the cut and the exterior come from
the copy k, the interior from the copy l. -/
def assigned (j : ℕ) (x : Pairs) (k l : Bool) : System :=
  original t (if k = l then x else t.M.swap t.T (t.B.box j) x) k

/-- Working windows. All six options in both classes are tested at slack
5L from the ordinary maximum of the same system and class. -/
def Works (j : ℕ) (s : System) : Prop :=
  let V := windows t.B j
  Windows.Admissible s ∧ Windows.Fits V s ∧ Windows.Catches V s t.L

/-- J_r at the interior copy l. -/
def aligned (j : ℕ) (x : Pairs) (l : Bool) : Prop :=
  (∀ k, Works t j (assigned t j x k l)) ∧
    Arrays (windows t.B j) (assigned t j x true l) (assigned t j x false l)

/-- Exchange C_r in the two copies, fill the smaller holes I_r, and test
the inner shells on whole spatial slices. -/
def patch (j : ℕ) : Ordered.Radius Pairs (Clock × Clock) :=
  Exchange.Radii.radius (t.M.swap t.T) (t.M.fill t.T) (weights t) (t.B.hole j) (t.B.box j)
    (t.inner j) (fun l => {x | aligned t j x l})

/-- G_r of E:sh-exchange-1. The inner test holds, and two independent
fresh fillings pass it without J_r with probability zero. -/
def success (j : ℕ) : Set Pairs := Ordered.good t.M.fresh (patch t j)

end TetrominoDeposition.Sh.Upright.Matching

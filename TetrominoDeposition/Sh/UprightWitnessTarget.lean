/-
Le Chen. T:sh-order, I12c. Deterministic part of B3 in P:sh-bar-exchange. Book, Chapter
20. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightPathsTarget
public import TetrominoDeposition.Sh.UprightFamilyTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Witness

open Graphical (Counts Time)
open Shells
open Anchor (pre)

/-- One age-site pair and the two ordered classes. The cut is specified
in backward age and the readers use the physical time r. -/
structure Datum where
  m : Counts
  H : Time
  list : Ordered.Offers
  o : Exchange.Cut

namespace Datum

variable (d : Datum)

def r : Time := ((d.H : ℝ) - d.o.1).toNNReal

def Quiet : Prop :=
  Graphical.good d.m ∧ d.o.1 ∈ Ioo 0 (d.H : ℝ) ∧
    (∀ k, d.list.site k < d.list.j) ∧ ∀ x, ¬ Graphical.ring d.m x d.r

def data : CutData := cutData d.m d.r d.H d.list

def Y : ℝ := Bar.meetCount d.m d.H d.H (uprightOffers d.list) d.o

def Positive : Prop := 0 < d.data.X d.o.2 + d.Y

def reach : ℝ := Bar.reachVal d.m Bar.edgeMarks d.H d.H (uprightOffers d.list)

def depth : ℝ := Bar.stepsVal d.m Bar.edgeMarks d.H d.H (uprightOffers d.list)

/-- true is the left list, false the singleton with zero offer. -/
def offers (left : Bool) : Price :=
  if left then Free d.list.site d.list.offer
  else Free (m := 1) (fun _ => d.list.j) (fun _ => 0)

def site (left : Bool) : ℤ := if left then d.o.2 else d.o.2 + 1

/-- Optimal among all prefixes of this class to the specified site,
including the initial offer. -/
def BestPrefix (left : Bool) (p : History) : Prop :=
  path d.m (pre d.H) (pre d.r) p ∧ p.finish = d.site left ∧
    ∃ v, scored (d.offers left) p v ∧
      IsGreatest {x | ∃ q, path d.m (pre d.H) (pre d.r) q ∧
        q.finish = d.site left ∧ scored (d.offers left) q x} v

def BestRest (i : ℤ) (p : History) : Prop :=
  path d.m (pre d.r) (pre 0) p ∧ p.start = i ∧
    IsGreatest {x | ∃ q, path d.m (pre d.r) (pre 0) q ∧ q.start = i ∧ pay q = x} (pay p)

/-- No insertion occurs in the path used for the count. -/
def Through (left : Bool) (b : ℝ) (p : History) : Prop :=
  contender d.m (pre d.H) (pre 0) (d.offers left) b p ∧
    p.site (pre d.r) = d.site left ∧
    d.BestPrefix left (p.restrict (pre d.H) (pre d.r)) ∧
    d.BestRest (d.site left) (p.restrict (pre d.r) (pre 0))

/-- Only the reach at this cut and the continuation gradients are
needed here. K can be any common bound, including C₅ times the horizon. -/
def Bounds (K R : ℝ) : Prop :=
  0 ≤ K ∧ 0 ≤ R ∧
    (∀ p, path d.m (pre d.H) (pre d.r) p →
      (p.start = d.list.j ∨ ∃ k, d.list.site k = p.start) → |(p.finish : ℝ)| ≤ K) ∧
    ∀ i j : ℤ, |(i : ℝ)| ≤ K + 5 → |i - j| ≤ 3 →
      |(d.data.cont i).unbotD 0 - (d.data.cont j).unbotD 0| ≤ R

end Datum

/-- Strict labels and disjointness have no exceptional event. Disjointness
applies to any two best prefixes, including after rerouting in B4. -/
def Strict : Prop :=
  ∀ d : Datum, d.Quiet → d.Positive →
    (d.data.prices d.o.2).Nonempty ∧
      ∀ p q, d.BestPrefix true p → d.BestPrefix false q → p.Apart q none

/-- Size bounds at the port's rational probes, before any gradient test. -/
def PriceCap : Prop :=
  ∀ d : Datum, d.Quiet → d.Positive →
    d.data.X d.o.2 ≤ 16 * (2 + d.depth)^2 ∧ d.Y ≤ 2 ∧ |(d.o.2 : ℝ)| ≤ d.reach + 1

/-- The same two paths and the same estimate work for all large caps. -/
def Paths : Prop :=
  ∀ d : Datum, d.Quiet → d.Positive → ∀ K R, d.Bounds K R →
    d.data.X d.o.2 ≤ 16 * (4 + R)^2 ∧
    (∃ p q, d.Through true (5*R+5) p ∧ d.Through false (5*R+5) q ∧
      (p.restrict (pre d.H) (pre d.r)).Apart (q.restrict (pre d.H) (pre d.r)) none) ∧
    ∀ L : ℝ, 5*R+5 ≤ L → d.data.XL d.o.2 L = d.data.X d.o.2

end TetrominoDeposition.Sh.Upright.Witness

namespace TetrominoDeposition.Sh

/-- B3 at a ring-free cut of positive weight. The high-probability
simultaneous gradient estimate is a separate statement. -/
def UprightWitness.{u} : Prop :=
  UprightPaths.{u} → Upright.PriceUnits → Upright.Witness.Strict ∧
    Upright.Witness.PriceCap ∧ Upright.Witness.Paths

end TetrominoDeposition.Sh

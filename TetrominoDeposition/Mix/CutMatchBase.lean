/-
Le Chen. A part of the proof: the tests, the changes and the lines of X10 with the units of
space and of cost apart. They are those of `Mix/CutMatchTarget` and `Mix/StripLinesTarget`, written
for two functions of the radius, so that the proof of X10 can be followed.
-/
module

public import TetrominoDeposition.Mix.CutMatchTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Cell (AxisZ Copies Horizon Tag exchangeAt fillAt)
open Shells
open Shells.Variables (side)
open Shells.Lines (Datum)

/-- The unit of space W and the unit of cost B at each radius, and the longest duration of an
offered path. In X10 the first is B², and the last is the bound R for the sites as well. -/
structure Spans where
  W : ℝ → ℝ
  B : ℝ → ℝ
  last : ℝ

/-- The units of one radius, with the longest duration N. -/
def spans (U : Units) (N : ℝ) : Spans := ⟨fun _ => U.w, fun _ => U.b, N⟩

/-! ### Lines, from `Mix/StripLinesTarget` -/

abbrev Near (S : Spans) (a r d e : ℝ) (l : Datum) (p : History) : Prop :=
  NearLine (S.W r) a r d e l p

abbrev Follows (S : Spans) (v a r d e s : ℝ) (l : Datum) (X : AxisZ) : Prop :=
  FollowsLine (S.W r) (S.B r) v a r d e s l X

abbrev Single (S : Spans) (v a r d e s H : ℝ) {k : ℕ} (l : Fin k → Datum) (N : Set (ℝ × Tag))
    (X : AxisZ) : Prop :=
  SingleLine (S.W r) (S.B r) v a r d e s H l N X

/-! ### Tests and changes, from `Mix/CutMatchTarget` -/

/-- The clocks at times |t| ≤ hr and sites |i| ≤ D W_r. At h = 1 this is C_r of
E:tt-hole and the cylinder of the shell estimates, at small h it is I_r. -/
def hole (S : Spans) (r D h : ℝ) : Horizon :=
  fun p => if |(p.1 : ℝ)| ≤ D * S.W r then (h*r).toNNReal else 0

/-- Assignment (k,l): the exterior of C_r from the copy k, its interior from l. -/
def assigned (S : Spans) (r D : ℝ) (Z : Copies) (k l : Bool) : AxisZ :=
  if k = l then side k Z else side k (exchangeAt (hole S r D 1) Z)

/-- Test 1 for one clock field: the four path estimates under every option, at
finitely many triples (K,A,η), for offered paths of
duration at most S.last and offers within R. -/
def Tested (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (S : Spans) (v r h R : ℝ)
    (X : AxisZ) : Prop :=
  ∀ o : ZeroOption, ∀ φ ∈ Φ,
    let L := E.C * (1+φ.1+φ.2.1)^E.k
    let d := E.δ φ.1 φ.2.1 φ.2.2
    Variables.BoundedPaths X o v r (S.W r) (S.B r) 8 φ.1 φ.2.1 L d φ.2.2 ∧
    Variables.Connections X o v r (S.W r) (S.B r) 8 φ.1 (1/16) L d φ.2.2 ∧
    OfferedPaths X o v r (S.W r) (S.B r) 8 φ.1 L d φ.2.2 S.last R ∧
    Variables.Returns X o v r (S.W r) (S.B r) φ.1 h φ.2.2

/-- All four assignments are regular, have no launch at the times -hr and hr of the
windows, and pass test 1. A launch at hr would count in the array at V₊. -/
def Admitted (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (S : Spans) (v r D h R : ℝ)
    (Z : Copies) : Prop :=
  ∀ k l, RegularAxis (assigned S r D Z k l) ∧
    (∀ z : Tag, ¬ Launch (assigned S r D Z k l) (-(h*r)) z ∧
      ¬ Launch (assigned S r D Z k l) (h*r) z) ∧
    Tested E Φ S v r h R (assigned S r D Z k l)

/-- Tests 2 and 3 for one original system, with all slacks at most τ B(r). -/
structure Original (S : Spans) (r D₀ ξ ξ' w τ R : ℝ) (s : System) : Prop where
  good : s.Admissible
  room : 8*r ≤ s.cut.1 ∧ 8*r ≤ s.rest ∧ s.hor ≤ S.last
  sites : (∀ k, |(s.list.site k : ℝ) - s.cut.2| ≤ R) ∧ |(s.list.j : ℝ) - s.cut.2| ≤ R
  paths : PathsAt s.counts s.bits s.hor s.list s.cut (τ * S.B r)
  options : ∀ o ∈ sixOptions, ∀ (J : Bool) (p : History) (c : ℝ), s.Runs o J p c →
    c + p.reward ≤ s.best J + τ * S.B r
  meets : s.MeetsMany r (S.W r) (S.B r) D₀ ξ ξ' w

/-- The windows V₋ and V₊ at relative times −hr and hr, and |x| < D/2 between. -/
def windows (S : Spans) (r D h w : ℝ) : WindowPair where
  u := h*r
  w := h*r
  first := siteWindow 0 (w * S.W r)
  second := siteWindow 0 (w * S.W r)
  region := {q | |(q.2 : ℝ)| < D/2 * S.W r}

/-- A change that only adds finitely many launches, inside the four strips and at
|x| < D-1. They are found from the clocks of the strips and the randomness a. The
clauses hold at every point: where an addition is impossible, none is made. -/
structure Adds (S : Spans) (r D : ℝ) {A : Type} [MeasurableSpace A]
    (pts : Exchange.Clock × Exchange.Clock → A → Bool → Set (ℝ × Tag))
    (c : Exchange.Clock × Exchange.Clock → A → Exchange.Clock × Exchange.Clock) : Prop where
  meas : Measurable (uncurry c)
  reads : ∀ X Y, SameStrips r X Y → ∀ a, pts X a = pts Y a
  inside : ∀ X a k, (pts X a k).Finite ∧ ∀ q ∈ pts X a k,
    r/2 < |q.1| ∧ |q.1| < 2*r ∧ |(q.2.1 : ℝ)| < (D-1) * S.W r
  adds : ∀ X a k t z, Launch (side k (c X a)).1 t z ↔
    Launch (side k X).1 t z ∨ (t,z) ∈ pts X a k

end TetrominoDeposition.Mix.CutMatching

/-
Le Chen. T:sh-order, I14d. J1 of L:sh-i14, the first success. Book, Chapter 20.
Uses the common definitions. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightMatchTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function

namespace TetrominoDeposition.Sh.Upright.Matching

open Shells
open Cell (AxisZ Tag)
open Exchange (Pairs System)
open Shells.Variables (radius)

/-- The two-sided axis X shows the launches of the system s inside its
horizon. The part of X beyond the horizon is free. -/
def Sees (X : AxisZ) (s : System) : Prop :=
  ∀ (t : ℝ) (z : Tag), -s.cut.1 ≤ t → t < s.rest → (Launch X t z ↔ Launch s.axis t z)

variable (t : Swap.Trial)

/-- The recentered axes of the four systems, read off the exchanged
clocks at the cuts. The diagonal gives the two originals. -/
def Link : Prop :=
  ∀ o ∈ t.region ×ˢ t.region, ∀ j, ∀ᵐ x ∂t.M.fixed o, ∀ k l,
    Sees (Exchange.Match.assigned t.B.S (radius j) t.B.D (t.viewAt x) k l)
      (assigned t j x k l)

/-- For each pair of deterministic bulk cuts, before any adaptive choice. -/
def First : Prop :=
  ∀ o ∈ t.region ×ˢ t.region, ∀ js, t.spaced js →
    let Q := t.M.fixed o
    let rs := js.map (patch t)
    let f := Ordered.exchange t.M.fresh rs
    let E := Ordered.stopped t.M.fresh rs
    (∀ j ∈ t.indices, MeasurableSet (success t j) ∧
      ∀ᵐ x ∂Q, x ∈ success t j → ∀ l, aligned t j x l) ∧
    MeasurableSet E ∧ (∀ x, Ordered.first t.M.fresh rs (f x) = Ordered.first t.M.fresh rs x) ∧
    Involutive f ∧ MeasurePreserving f Q Q ∧
    (∀ᵐ x ∂Q, x ∈ E → ∀ k, weights t (f x) k = weights t x (!k))

/-- One threshold in n for all lists, offers, cuts and lists of radii. -/
def FirstSuccess (B : Swap.Setting) (M : Swap.Space) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ l : Bool → Ordered.Offers, let t : Swap.Trial := ⟨B,M,n,l⟩
    t.Allowed → Link t ∧ First t

/-- The readers of the shells are any which satisfy the local clauses of
IV.2 for this clock law. Their probability bounds are not used. -/
def FirstStops : Prop :=
  ∀ (M : Swap.Space) (B : Swap.Setting) (g : ℝ → ℝ), M.Law → B.S.Physical g →
    B.Geometry → 0 < B.b₀ → B.ρ ∈ Ioo 0 (1/2) → B.ζ ∈ Ioc 0 B.ρ →
    B.a ∈ Ioc 0 (Upright.Cuts.eta B.S * min (B.ρ/16) (B.ζ/8)) →
    Variables.LocalTests B.S.B (M.fresh.map Exchange.values) B.U → FirstSuccess B M

end TetrominoDeposition.Sh.Upright.Matching

namespace TetrominoDeposition.Sh

/-- J1 from the bar's finite searches and the two-window comparison. -/
def UprightFirst.{u} : Prop :=
  UprightPaths.{u} → Upright.Windows.Comparison → Upright.Matching.FirstStops

end TetrominoDeposition.Sh

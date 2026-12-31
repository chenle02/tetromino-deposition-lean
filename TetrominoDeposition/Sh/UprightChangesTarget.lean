/-
Le Chen. T:sh-order, I14a. W1 of L:sh-i14, the eight changes and the lines prescribed by
the two original witnesses. Book, Chapter 20. Adapts Exchange.MatchChangesTarget to the
bar kernels of I13g. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightFirstTarget
public import TetrominoDeposition.Sh.UprightRefillTarget
public import TetrominoDeposition.Sh.UprightCrossingsTarget
public import TetrominoDeposition.Exchange.MatchChangesTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.Matching

open Graphical (Counts)
open Shells
open Anchor (pre)
open Cell (AxisZ Copies Tag fillAt)
open Exchange (Cut Clock values sixOptions)
open Exchange.Match (Bounds stripStart stripSpan stripLines owner)
open Shells.Variables (Scales side)
open Shells.Lines (Datum Allowed)

universe u

/-! ### Test 1 and the admitted fillings -/

/-- IV.2 for one axis in the bar cost, under every option and at finitely
many triples (K,A,η), with time radius 8 and gap 1/16. R bounds the
durations and the starts. -/
def Tested (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (S : Scales) (v r h R : ℝ)
    (X : AxisZ) : Prop :=
  ∀ o : ZeroOption, ∀ φ ∈ Φ,
    let L := E.C * (1+φ.1+φ.2.1)^E.k
    let d := E.δ φ.1 φ.2.1 φ.2.2
    Swaps.BoundedPaths X o v r (S.W r) (S.B r) 8 φ.1 φ.2.1 L d φ.2.2 ∧
    Swaps.Connections X o v r (S.W r) (S.B r) 8 φ.1 (1/16) L d φ.2.2 ∧
    Swaps.LongPaths X o v r (S.W r) (S.B r) 8 φ.1 L d φ.2.2 R ∧
    Swaps.Returns X o v r (S.W r) (S.B r) φ.1 h φ.2.2

/-- A regular axis with no launch on the two window faces, passing test 1. -/
def Passes (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (S : Scales) (v r h R : ℝ)
    (X : AxisZ) : Prop :=
  RegularAxis X ∧ (∀ z : Tag, ¬ Launch X (-(h*r)) z ∧ ¬ Launch X (h*r) z) ∧
    Tested E Φ S v r h R X

/-- Test 1 in all four assignments, the diagonal being the two copies.
A filling f of the holes is admitted when the filled copies satisfy this
before the additions. -/
def Admitted (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (S : Scales) (v r D h R : ℝ)
    (Z : Copies) : Prop :=
  ∀ k l, Passes E Φ S v r h R (Exchange.Match.assigned S r D Z k l)

/-! ### Test 2 and the witnesses of one original -/

/-- The part of test 2 on the system and its options, with every error at
most τ. An option may beat the ordinary maximum by τ b(r). -/
structure Ready (S : Scales) (r L τ R : ℝ) (d : Cuts.Data) (m : Counts) (o : Cut) : Prop where
  admissible : Windows.Admissible (Refill.system d m o)
  slack : 0 < L ∧ 5*L ≤ τ * S.B r
  room : 8*r ≤ o.1 ∧ o.1 + 8*r ≤ d.H ∧ (d.H : ℝ) ≤ R
  sites : (∀ k, |(d.list.site k : ℝ) - o.2| ≤ R) ∧ |(d.list.j : ℝ) - o.2| ≤ R
  options : let s := Refill.system d m o
    ∀ opt ∈ sixOptions, ∀ J p c, s.Runs opt J p c →
      c + pay p ≤ Windows.best s J + τ * S.B r ∧
      (Windows.best s J - 5*L ≤ c + pay p → Refill.AtCut opt p (τ * S.W r))

/-- The disjoint ordinary witnesses through z and z+1. True is the left
list. The offers a are those which realize the slack L. -/
def Witnesses (d : Cuts.Data) (m : Counts) (o : Cut) (L : ℝ) (p : Bool → History)
    (a : Bool → ℝ) : Prop :=
  Refill.WitnessPair d m o L p ∧
  ∀ J, d.offers J (p J).start (p J).finish (a J) ∧
    Windows.best (Refill.system d m o) J - L ≤ a J + pay (p J)

/-! ### The lines of E:sh-match-2 -/

section Data

variable (S : Scales) (v r : ℝ) (d : Cuts.Data) (m : Counts) (o : Cut)
  (p : Bool → History) (a : Bool → ℝ)

/-- The input face at the scaled time u from the cut. -/
def face (u : ℝ) : Layer := before (o.1 + u*r - d.H)

/-- y_J(u). -/
def place (J : Bool) (u : ℝ) : ℝ := (((p J).site (face r d o u) : ℝ) - o.2) / S.W r

/-- The cost from u to the end in units b(r). -/
def rest (J : Bool) (u : ℝ) : ℝ :=
  cost v ((p J).restrict (face r d o u) (pre 0)) / S.B r

/-- q_J(u), with the normalization q_A(0) = 0. -/
def tail (J : Bool) (u : ℝ) : ℝ := rest S v r d o p J u - rest S v r d o p true 0

/-- p_J(u). The prefix includes the negative offer once, and m_J is
v N - M_J for the ordinary maximum of the class J in this original. -/
def head (J : Bool) (u : ℝ) : ℝ :=
  (cost v ((p J).restrict (pre d.H) (face r d o u)) - a J -
    (v * d.H - Windows.best (Refill.system d m o) J)) / S.B r + rest S v r d o p true 0

/-- s_A = -1 and s_j = 1. The class A comes first, from the left. -/
def mark (j : Fin 2) : ℝ := if j = 0 then -1 else 1
def left (j : Fin 2) : Bool := decide (j = 0)

/-- The entries of one original in E:sh-match-2: both ends and the offset
of each line. Strips 0 and 3 use the exterior copy, 1 and 2 the interior. -/
def lines : ∀ i : Fin 4, Fin (stripLines i) → Datum
  | 0 => fun j : Fin 2 => (place S r d o p (left j) (-2), mark j,
      -head S v r d m o p a (left j) (-2))
  | 1 => fun j : Fin 2 => (mark j, place S r d o p (left j) (-1/2),
      head S v r d m o p a (left j) (-1/2))
  | 2 => fun _ : Fin 1 => (place S r d o p true (1/2), 0, tail S v r d o p true (1/2))
  | 3 => fun _ : Fin 1 => (0, place S r d o p true 2, -tail S v r d o p true 2)

end Data

/-- The deterministic part of W1 in one original. Dc and D₁ depend on the
bounds of IV.2 and δ on ξ as well. Each accuracy ε has its own tests,
errors and radius. Only the first meeting test of R4 is needed, so the
second slack ξ' and the width w are arbitrary. -/
def LineData (S : Scales) (v : ℝ) : Prop :=
  ∀ E : Bounds, ∃ Dc D₁ : ℝ, 2 ≤ Dc ∧ 1 ≤ D₁ ∧ ∀ D₀ : ℝ, D₁ ≤ D₀ →
  ∀ ξ : ℝ, ξ ∈ Ioc 0 1 → ∃ δ : ℝ, δ ∈ Ioo 0 1 ∧ ∀ ε : ℝ, 0 < ε →
  ∃ (Φ : Finset (ℝ × ℝ × ℝ)) (τ r₀ : ℝ),
    (∀ φ ∈ Φ, 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2) ∧ 0 < τ ∧ S.t₀ ≤ r₀ ∧
  ∀ r : ℝ, r₀ ≤ r → ∀ h : ℝ, h ∈ Ioo 0 (1/16) → ∀ L R ξ' w : ℝ,
  ∀ (X : AxisZ) (d : Cuts.Data) (m : Counts) (o : Cut) (p : Bool → History) (a : Bool → ℝ),
    Passes E Φ S v r h R X → Sees X (Refill.system d m o) →
    Ready S r L τ R d m o → Witnesses d m o L p a → Refill.Tests S d m o r D₀ ξ ξ' w →
    (∀ i, Allowed Dc δ (stripSpan i) (lines S v r d m o p a i)) ∧
    |tail S v r d o p false 0| ≤ ε ∧
    ∀ J u, |u| ≤ 8 →
      |place S r d o p J u| ≤ Dc ∧ |head S v r d m o p a J u| ≤ Dc ∧
      |tail S v r d o p J u| ≤ Dc ∧
      head S v r d m o p a J u + tail S v r d o p J u ∈ Icc 0 ε

/-! ### The eight changes -/

/-- The strip i in coordinates about the cut, for lines bounded by Dc. -/
def strip (S : Scales) (v r Dc : ℝ) (i : Fin 4) : Crossing.Strip :=
  ⟨S, v, r, stripSpan i, Dc, stripStart r i, 0⟩

/-- D3 in every strip of every assignment. The lines of the outer strips
belong to the exterior copy and those of the inner strips to the interior.
Only the additions which the assignment shows in the strip count. -/
def Lined (S : Scales) (v r Dc D e Hc : ℝ) (σ : Fin 4 → ℝ) (pts : Bool → Set (ℝ × Tag))
    (l : ∀ i : Fin 4, Bool → Fin (stripLines i) → Datum) (Y : Copies) : Prop :=
  ∀ (k k' : Bool) (i : Fin 4),
    (strip S v r Dc i).succeeds (l i (owner i k k')) e (σ i) Hc
      {q ∈ Exchange.Match.seen S r D pts k k' |
        q.1 ∈ Ioo (stripStart r i) (stripStart r i + stripSpan i*r)}
      (Exchange.Match.assigned S r D Y k k')

/-- The probabilistic part of W1. The savings precede the clock law. The
change c and the test G precede the lines, hence the cuts, the lists and
the witnesses. For almost every pair of clocks in G and all allowed lines,
one event H of the randomness serves every filling which leaves the
copies regular, at every width h of the holes, and all four assignments. -/
def EightChanges (S : Scales) (v : ℝ) : Prop :=
  ∀ Dc D δ Hc e η : ℝ, 2 ≤ Dc → Dc+3 < D → δ ∈ Ioo 0 1 → Dc+1 < Hc →
    e ∈ Ioo 0 (δ/20) → η ∈ Ioo 0 1 →
  ∃ q C r₀ : ℝ, q ∈ Ioc 0 1 ∧ 0 < C ∧ S.t₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
  ∃ σ : Fin 4 → ℝ, (∀ i, 10*Hc ≤ σ i ∧ σ i ≤ C) ∧
  Crossing.UnderClocks.{u} fun μ =>
  ∃ (A : Type) (_ : MeasurableSpace A) (κ : Measure A) (_ : IsProbabilityMeasure κ)
    (pts : Clock × Clock → A → Bool → Set (ℝ × Tag))
    (c : Clock × Clock → A → Clock × Clock),
  Exchange.Match.Adds S r D pts c ∧
  (∀ X a k, ∀ u ∈ pts X a k, u.2.2 = true ∧
    ∃ i, u.1 ∈ Ioo (stripStart r i) (stripStart r i + stripSpan i*r)) ∧
  ∀ (θ : Measure Clock) [IsProbabilityMeasure θ], θ.map Subtype.val = μ →
    ((θ.prod θ).prod κ).map (uncurry c) ≤ ENNReal.ofReal C • θ.prod θ ∧
    ∃ G : Set (Clock × Clock), MeasurableSet G ∧ 1-η ≤ (θ.prod θ).real G ∧
      (∀ X Y, Exchange.Match.SameStrips r X Y → (X ∈ G ↔ Y ∈ G)) ∧
      ∀ᵐ X ∂θ.prod θ, X ∈ G →
        ∀ l : ∀ i : Fin 4, Bool → Fin (stripLines i) → Datum,
          (∀ i k, Allowed Dc δ (stripSpan i) (l i k)) →
        ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal q ≤ κ H ∧
          ∀ x ∈ H, ∀ h : ℝ, h ∈ Ioo 0 (1/16) → ∀ f : Copies,
            let b := Exchange.Match.hole S r D h
            (∀ k, RegularAxis (side k (fillAt b (values X) f))) →
            Lined S v r Dc D e Hc σ (pts X x) l (fillAt b (values (c X x)) f)

end TetrominoDeposition.Sh.Upright.Matching

namespace TetrominoDeposition.Sh

open Shells Shells.Variables

/-- W1 in its two parts. One reader supplies D3 for both durations. -/
structure UprightChanges.{u} : Prop where
  changes : ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    ∀ read : Insertion.Reader, Insertion.Extraction read →
      (∀ d D δ H e η : ℝ, Upright.Crossing.Parameters d D δ H e η →
        Upright.Crossing.Prescribed.{u} read S (g 0) d D δ H e η) →
      Upright.Matching.EightChanges.{u} S (g 0)
  lines : UprightPaths.{u} → Upright.PriceUnits →
    ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g → 0 ≤ g 0 →
      Upright.Matching.LineData S (g 0)

end TetrominoDeposition.Sh

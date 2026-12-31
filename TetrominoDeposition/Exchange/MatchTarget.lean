/-
Le Chen. Matching the arrays of two windows by a random change. Book, Chapter 16
(P:tt-match). Statement only.
-/
module

public import TetrominoDeposition.Exchange.OperationsTarget
public import TetrominoDeposition.Exchange.OptionsManyTarget
public import TetrominoDeposition.Shells.Variables.Paths
public import TetrominoDeposition.Shells.LinesTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Exchange.Match

open Shells
open Cell (AxisZ Copies Horizon Tag exchangeAt fillAt)
open Graphical (Counts)
open Shells.Variables (Scales side)

/-- The clocks at times |t| ≤ hr and sites |i| ≤ D W_r. At h = 1 this is C_r of
E:tt-hole and the cylinder of the shell estimates, at small h it is I_r. -/
def hole (S : Scales) (r D h : ℝ) : Horizon :=
  fun p => if |(p.1 : ℝ)| ≤ D * S.W r then (h*r).toNNReal else 0

/-- Assignment (k,l): the exterior of C_r from the copy k, its interior from l. -/
def assigned (S : Scales) (r D : ℝ) (Z : Copies) (k l : Bool) : AxisZ :=
  if k = l then side k Z else side k (exchangeAt (hole S r D 1) Z)

/-- The constants of the path estimates of P:tt-shells at time radius 8 and gap
1/16: the polynomial C(1+K+A)^k, and the tolerance δ for each K, A, η. -/
structure Bounds where
  C : ℝ
  k : ℕ
  δ : ℝ → ℝ → ℝ → ℝ
  one : 1 ≤ C
  pos : ∀ K A η, 1 ≤ K → 1 ≤ A → 0 < η → 0 < δ K A η

/-- Test 1 for one clock field: the four path estimates under every option, at
finitely many triples (K,A,η), for paths of duration at most R. -/
def Tested (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (S : Scales) (v r h R : ℝ)
    (X : AxisZ) : Prop :=
  ∀ o : ZeroOption, ∀ φ ∈ Φ,
    let L := E.C * (1+φ.1+φ.2.1)^E.k
    let d := E.δ φ.1 φ.2.1 φ.2.2
    Variables.BoundedPaths X o v r (S.W r) (S.B r) 8 φ.1 φ.2.1 L d φ.2.2 ∧
    Variables.Connections X o v r (S.W r) (S.B r) 8 φ.1 (1/16) L d φ.2.2 ∧
    Variables.LongPaths X o v r (S.W r) (S.B r) 8 φ.1 L d φ.2.2 R ∧
    Variables.Returns X o v r (S.W r) (S.B r) φ.1 h φ.2.2

/-- All four assignments are regular, have no launch at the times -hr and hr of the
windows, and pass test 1. A launch at hr would count in the array at V₊. -/
def Admitted (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (S : Scales) (v r D h R : ℝ)
    (Z : Copies) : Prop :=
  ∀ k l, RegularAxis (assigned S r D Z k l) ∧
    (∀ z : Tag, ¬ Launch (assigned S r D Z k l) (-(h*r)) z ∧
      ¬ Launch (assigned S r D Z k l) (h*r) z) ∧
    Tested E Φ S v r h R (assigned S r D Z k l)

/-- Tests 2 and 3 for one original system, with all slacks at most τ b(r). -/
structure Original (S : Scales) (r D₀ ξ ξ' w τ R : ℝ) (s : System) : Prop where
  good : s.Admissible
  room : 8*r ≤ s.cut.1 ∧ 8*r ≤ s.rest ∧ s.hor ≤ R
  sites : (∀ k, |(s.list.site k : ℝ) - s.cut.2| ≤ R) ∧ |(s.list.j : ℝ) - s.cut.2| ≤ R
  paths : PathsAt s.counts s.bits s.hor s.list s.cut (τ * S.B r)
  options : ∀ o ∈ sixOptions, ∀ (J : Bool) (p : History) (c : ℝ), s.Runs o J p c →
    c + p.reward ≤ s.best J + τ * S.B r
  meets : s.MeetsMany r (S.W r) (S.B r) D₀ ξ ξ' w

/-- The windows V₋ and V₊ at relative times −hr and hr, and |x| < D/2 between. -/
def windows (S : Scales) (r D h w : ℝ) : WindowPair where
  u := h*r
  w := h*r
  first := siteWindow 0 (w * S.W r)
  second := siteWindow 0 (w * S.W r)
  region := {q | |(q.2 : ℝ)| < D/2 * S.W r}

/-- The windows work in t, and its three arrays agree with those of s: all
entries are present and corresponding arrays differ by one real constant each. -/
structure Agrees (V : WindowPair) (L : ℝ) (s t : System) : Prop where
  works : V.Catches t L
  entry : ∀ J : Bool, ∃ a : ℝ, ∀ i ∈ V.first, s.arrival V.u J i ≠ ⊥ ∧
    t.arrival V.u J i = s.arrival V.u J i + (a : WithBot ℝ)
  exit : ∃ a : ℝ, ∀ i ∈ V.second, s.exit V.w i ≠ ⊥ ∧
    t.exit V.w i = s.exit V.w i + (a : WithBot ℝ)

/-- The clocks at relative times r/2 ≤ |t| ≤ 2r, the four strips of E:tt-four. -/
def SameStrips (r : ℝ) (X Y : Clock × Clock) : Prop :=
  ∀ k t, r/2 ≤ |t| → |t| ≤ 2*r → ∀ z : Tag,
    (Launch (side k X).1 t z ↔ Launch (side k Y).1 t z)

/-- A change that only adds finitely many launches, inside the four strips and at
|x| < D-1. They are found from the clocks of the strips and the randomness a. The
clauses hold at every point: where an addition is impossible, none is made. -/
structure Adds (S : Scales) (r D : ℝ) {A : Type} [MeasurableSpace A]
    (pts : Clock × Clock → A → Bool → Set (ℝ × Tag))
    (c : Clock × Clock → A → Clock × Clock) : Prop where
  meas : Measurable (uncurry c)
  reads : ∀ X Y, SameStrips r X Y → ∀ a, pts X a = pts Y a
  inside : ∀ X a k, (pts X a k).Finite ∧ ∀ q ∈ pts X a k,
    r/2 < |q.1| ∧ |q.1| < 2*r ∧ |(q.2.1 : ℝ)| < (D-1) * S.W r
  adds : ∀ X a k t z, Launch (side k (c X a)).1 t z ↔
    Launch (side k X).1 t z ∨ (t,z) ∈ pts X a k

/-- P:tt-match in coordinates about the two cuts, for the ordinary clock law μ.
The change, its law ρ, the saving σ and the test G come before the cuts, the lists
and the offers. For almost every input in G whose two systems pass the tests there
is a set H of the randomness, of probability at least q, that serves all admitted
fillings v of I_r and all assignments. A changed system t has the horizon, list and
cut of the original k and the changed clocks of the assignment (k,l). -/
def Matching (μ : Measure AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∀ E : Bounds, ∃ D₀ D₁ : ℝ, 1 ≤ D₀ ∧ D₀ ≤ D₁ ∧ ∀ D, D₁ ≤ D →
  ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ w : ℝ, 0 < w ∧ w < 1/4 ∧
  ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ ξ → ∃ (Φ : Finset (ℝ × ℝ × ℝ)) (h₀ : ℝ),
    (∀ φ ∈ Φ, 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2) ∧ 0 < h₀ ∧ h₀ < 1/16 ∧
  ∀ h : ℝ, 0 < h → h ≤ h₀ → ∃ τ : ℝ, 0 < τ ∧
  ∀ η : ℝ, 0 < η → η < 1 → ∃ q M r₀ : ℝ, 0 < q ∧ 0 < M ∧ S.t₀ ≤ r₀ ∧
  ∀ r : ℝ, r₀ ≤ r → ∃ σ : ℝ,
  ∃ (A : Type) (_ : MeasurableSpace A) (ρ : Measure A) (_ : IsProbabilityMeasure ρ)
    (pts : Clock × Clock → A → Bool → Set (ℝ × Tag))
    (c : Clock × Clock → A → Clock × Clock), Adds S r D pts c ∧
  ∀ (θ : Measure Clock) [IsProbabilityMeasure θ], θ.map Subtype.val = μ →
    ((θ.prod θ).prod ρ).map (uncurry c) ≤ ENNReal.ofReal M • θ.prod θ ∧
    ∃ G : Set (Clock × Clock), MeasurableSet G ∧ 1-η ≤ (θ.prod θ).real G ∧
      (∀ X Y, SameStrips r X Y → (X ∈ G ↔ Y ∈ G)) ∧
      ∀ᵐ X ∂θ.prod θ, X ∈ G → ∀ (L R : ℝ) (s : Bool → System), 0 < L → 5*L ≤ τ * S.B r →
        (∀ k, (s k).axis = (side k X).1 ∧ Original S r D₀ ξ ξ' w τ R (s k)) →
        Admitted E Φ S v r D h R (values X) →
        ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal q ≤ ρ H ∧ ∀ a ∈ H, ∀ f : Copies,
          Admitted E Φ S v r D h R (fillAt (hole S r D h) (values X) f) →
          ∀ (k l : Bool) (t : System), t.Admissible →
            t.hor = (s k).hor → t.list = (s k).list → t.cut = (s k).cut →
            t.axis = assigned S r D (fillAt (hole S r D h) (values (c X a)) f) k l →
            Agrees (windows S r D h w) L (s l) t ∧
              ∀ J, |t.best J - (s k).best J - σ * S.B r| ≤ S.B r

/-- X10, from the prescribed lines of X09 for the same clocks, velocity and scale. -/
def MatchSupply.{u} : Prop :=
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let Q := P.map (Cell.stored N B)
      let v := Cell.velocity P N (Cell.marks ∘ B)
      ∀ S : Scales, S.Physical v → Lines.Prescribed (Q.prod Q) S (v 0) →
        Matching (Q.prod Q) S (v 0)

end TetrominoDeposition.Exchange.Match

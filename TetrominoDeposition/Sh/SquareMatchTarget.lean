/-
Le Chen. T:sh-order, W1–W3, P:sh-match, L:sh-w2, L:sh-w3, and the assembly of the exchange
input Swap.Supplies. Book, Chapter 20. Statements only.
-/
module

public import TetrominoDeposition.Sh.VacancyLawsTarget
public import TetrominoDeposition.Sh.AnchorCrossingsTarget
public import TetrominoDeposition.Sh.AnchorExchangeTarget
public import TetrominoDeposition.Shells.Variables.Paths

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh

open Graphical Shells Anchor Exchange
open Cell (AxisZ Copies Tag fillAt)
open Shells.Variables (Scales Readers radius width side good assign nearTime nearSite
  Separated Visit LocalTests Exponential Rare Frequency)
open Cuts (Data)

universe u

namespace SquareMatch

/-! ### Ordinary paths in the square cost -/

/-- Range, partial costs and motion in the time box |t| ≤ T. -/
def Controlled (p : History) (v T R C δ η : ℝ) : Prop :=
  (∀ a, p.On none a → nearTime T a → nearSite R (p.site a)) ∧
  ∀ a b, p.On none a → p.On none b → a ≤ b → nearTime T a → nearTime T b →
    |Refill.cost v (p.restrict a b)| ≤ C ∧
    (time b - time a ≤ δ → |(p.site b : ℝ) - p.site a| ≤ η)

/-- Costs and ranges of the paths with one end in the window. -/
def BoundedPaths (X : AxisZ) (v r w b T K A L δ η : ℝ) : Prop :=
  ∀ p : History, p.Valid X none → nearTime (T*r) p.first → nearTime (T*r) p.last →
    (nearSite (K*w) p.start ∨ nearSite (K*w) p.finish) →
    -(L*b) ≤ Refill.cost v p ∧
    (p.duration ≤ δ*r → -(η*b) ≤ Refill.cost v p) ∧
    (Refill.cost v p ≤ A*b → Controlled p v (T*r) (L*w) (L*b) (δ*r) (η*w))

/-- The attained minimum over the ordinary paths with the given ends. -/
def Least (X : AxisZ) (v : ℝ) (a c : Layer) (i y : ℤ) (m : ℝ) : Prop :=
  IsLeast {x | ∃ p, Endpoints X none a c i y p ∧ x = Refill.cost v p} m

/-- Finite least costs, continuous in both ends, at time gaps ≥ gap r. -/
def Connections (X : AxisZ) (v r w b T K gap L δ η : ℝ) : Prop :=
  ∀ a c i y, Separated none r w T K gap a c i y →
    (∃ m, Least X v a c i y m ∧ |m| ≤ L*b) ∧
    ∀ a' c' i' y', Separated none r w T K gap a' c' i' y' →
      |time a - time a'| ≤ δ*r → |time c - time c'| ≤ δ*r →
      |(i : ℝ) - i'| ≤ δ*w → |(y : ℝ) - y'| ≤ δ*w →
      ∀ m m', Least X v a c i y m → Least X v a' c' i' y' m' → |m-m'| ≤ η*b

/-- Slack at most s against the ordinary paths with the same start and
a free end. The offer at the start cancels. -/
def NearFree (X : AxisZ) (v s : ℝ) (p : History) : Prop :=
  p.Valid X none ∧ ∀ q : History, q.Across X none p.first p.last →
    q.start = p.start → Refill.cost v p ≤ Refill.cost v q + s

/-- Near-optimal paths of any duration in [r,R] which visit the window. -/
def LongPaths (X : AxisZ) (v r w b T K L δ η R : ℝ) : Prop :=
  ∀ p : History, r ≤ p.duration → p.duration ≤ R →
    time p.first ≤ 0 → 0 ≤ time p.last → NearFree X v b p → nearSite R p.start →
      Visit p none (T*r) (K*w) → Controlled p v (T*r) (L*w) (L*b) (δ*r) (η*w)

/-- A cheap return to the same site across [-hr,hr], from any face. -/
def Returns (X : AxisZ) (v r w b K h η : ℝ) : Prop :=
  ∀ i : ℤ, nearSite (K*w) i → ∀ a c, IsLayer none a → IsLayer none c →
    time a = -(h*r) → time c = h*r →
    ∃ p, Endpoints X none a c i i p ∧ |Refill.cost v p| ≤ η*b ∧
      p.Confined none (siteWindow i (η*w))

/-! ### IV.2 for two copies and all assignments -/

/-- Each side after every list of exchanges at levels up to j. -/
def OnGood (B : ℝ → ℝ) (U : Readers) (G : ℝ → Set Copies) (σ Z d e n : ℝ)
    (P : AxisZ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ D, 1 ≤ D → ∀ j, n ^ d ≤ radius j → radius j ≤ n ^ e →
    ∀ z ∈ G D, z ∈ good U σ Z D j →
      ∀ L : List ℕ, (∀ l ∈ L, l ≤ j) → ∀ i,
        P (side i (assign B D L z)) (radius j) (width B (radius j)) (B (radius j))

/-- Shells.Variables.PathBounds in the square cost, ordinary paths only.
The constants precede D, the size and the tolerance η. -/
def PathBounds (B : ℝ → ℝ) (v : ℝ) (U : Readers) (G : ℝ → Set Copies)
    (σ d e P : ℝ) : Prop :=
  ∀ Z T gap : ℝ, 1 ≤ Z → 1 ≤ T → 0 < gap →
    ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧
    ∀ K A : ℝ, 1 ≤ K → 1 ≤ A →
      let L := C * (1+K+A)^k
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
        (∀ᶠ n : ℝ in atTop, OnGood B U G σ Z d e n fun X r w b =>
          BoundedPaths X v r w b T K A L δ η ∧
          Connections X v r w b T K gap L δ η ∧
          LongPaths X v r w b T K L δ η (n ^ P)) ∧
        ∀ h : ℝ, 0 < h → h ≤ δ →
          ∀ᶠ n : ℝ in atTop, OnGood B U G σ Z d e n fun X r w b =>
            Returns X v r w b K h η

/-- D. One family of readers for the probability clauses and the path bounds. G holds almost
surely on the clocks. Records alone do not read regularity, so this is not a statement about
the image law. -/
def TwoCopyShells : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    ∀ M : Swap.Space, M.Law → ∀ d e p : ℝ, 0 < d → d < e → e < p →
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
        ∃ (U : Readers) (G : ℝ → Set Copies), let Q := M.fresh.map values
          LocalTests S.B Q U ∧ Exponential Q U ∧ Rare Q U σ ∧ Frequency Q U σ d e ∧
          (∀ D, 1 ≤ D → ∀ᵐ x ∂M.fresh, values x ∈ G D) ∧
          PathBounds S.B (g 0) U G σ d e p

/-- IV.3(1) for the free lists, one exponent for each physical scale. -/
def DiameterRates : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    ∃ c₁ : ℝ, 0 < c₁ ∧ Swap.DiameterRate.{u} S c₁

/-! ### One radius -/

/-- Test 1 for one axis, at finitely many triples (K,A,η), with the time
radius 8 and the gap 1/16. R bounds the durations and the starts. -/
def Tested (E : Match.Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (S : Scales) (v r h R : ℝ)
    (X : AxisZ) : Prop :=
  ∀ φ ∈ Φ,
    let L := E.C * (1+φ.1+φ.2.1)^E.k
    let d := E.δ φ.1 φ.2.1 φ.2.2
    BoundedPaths X v r (S.W r) (S.B r) 8 φ.1 φ.2.1 L d φ.2.2 ∧
    Connections X v r (S.W r) (S.B r) 8 φ.1 (1/16) L d φ.2.2 ∧
    LongPaths X v r (S.W r) (S.B r) 8 φ.1 L d φ.2.2 R ∧
    Returns X v r (S.W r) (S.B r) φ.1 h φ.2.2

/-- A regular axis of departures alone, with no launch on the two window
faces, which passes test 1. -/
def Passes (E : Match.Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (S : Scales) (v r h R : ℝ)
    (X : AxisZ) : Prop :=
  RegularAxis X ∧ (∀ t i, ¬ Launch X t (i,false)) ∧
  (∀ z : Tag, ¬ Launch X (-(h*r)) z ∧ ¬ Launch X (h*r) z) ∧ Tested E Φ S v r h R X

/-- Test 1 in the four assignments, the two diagonals being the copies. -/
def Admitted (E : Match.Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (S : Scales) (v r D h R : ℝ)
    (Z : Copies) : Prop :=
  ∀ k l, Passes E Φ S v r h R (Match.assigned S r D Z k l)

/-- The axis X shows the departures of s about its cut. The part of the
axis after the end of the horizon is free. -/
def Sees (X : AxisZ) (s : Vacancy.Trial) : Prop :=
  ∀ t : ℝ, ∀ i : ℤ, t ≠ 0 → t ≤ s.rest → (Launch X t (i,true) ↔ s.launchAt t i)

/-- Test 2 and the position at the cut, both from R1, with all errors at
most τ. Negative option slack is allowed up to τ b(r). -/
structure Ready (S : Scales) (r L τ R : ℝ) (s : Vacancy.Trial) : Prop where
  valid : s.Valid
  quiet : s.Quiet
  room : 8*r ≤ s.o.1 ∧ 8*r ≤ s.rest ∧ (s.T : ℝ) ≤ R
  sites : ∀ J i, |((s.cls J).site i : ℝ) - s.o.2| ≤ R
  witnesses : Vacancy.Witnesses s.n s.T s.A s.B s.o (τ * S.B r)
  options : ∀ opt ∈ sixOptions, ∀ J p m q c, s.Runs opt J p m q c →
    c ≤ s.best J + τ * S.B r ∧
    (s.best J - 5*L ≤ c → Refill.AtCut s.o p m q (τ * S.W r))

/-- V₋ on the before face at -hr and V₊ on the after face at hr, |x| ≤ w,
with the region |x| < D/2 between them. -/
def windows (S : Scales) (r D h w : ℝ) : Vacancy.Windows :=
  let sites := {i : ℤ | |(i : ℝ)| ≤ w * S.W r}
  ⟨before (-(h*r)), after (h*r), sites, sites, {q | |(q.2 : ℝ)| < D/2 * S.W r}⟩

/-- The originals. R4's tests are not used, so this holds at every radius
with passing shells. -/
def Originals (E : Match.Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (S : Scales)
    (v D w h τ : ℝ) : Prop :=
  ∃ r₀ : ℝ, S.t₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r → ∀ (L R : ℝ) (X : AxisZ) (s : Vacancy.Trial),
    0 < L → 5*L ≤ τ * S.B r → Passes E Φ S v r h R X → Sees X s → Ready S r L τ R s →
      let V := windows S r D h w
      V.Fits s ∧ V.Catches s L

/-- W1–W3 after the geometry is fixed. The changes, their law κ, the
saving σ and the additional test G precede the cuts, lists and offers. One
event H serves all admitted fillings f of I_r and all four assignments.
A changed system has the horizon, list and cut of the exterior k. -/
def Changed (E : Match.Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (M : Swap.Space) (S : Scales)
    (v D₀ D ξ ξ' w h τ : ℝ) : Prop :=
  ∀ η : ℝ, η ∈ Ioo 0 1 → ∃ p C r₀ : ℝ, p ∈ Ioc 0 1 ∧ 0 < C ∧ S.t₀ ≤ r₀ ∧
  ∀ r : ℝ, r₀ ≤ r → ∃ σ : ℝ,
  ∃ (A : Type) (_ : MeasurableSpace A) (κ : Measure A) (_ : IsProbabilityMeasure κ)
    (pts : Clock × Clock → A → Bool → Set (ℝ × Tag))
    (c : Clock × Clock → A → Clock × Clock),
    Match.Adds S r D pts c ∧ (∀ X a k q, q ∈ pts X a k → q.2.2 = true) ∧
    (M.fresh.prod κ).map (uncurry c) ≤ ENNReal.ofReal C • M.fresh ∧
    ∃ G : Set (Clock × Clock), MeasurableSet G ∧ M.fresh.real Gᶜ ≤ η ∧
      (∀ X Y, Match.SameStrips r X Y → (X ∈ G ↔ Y ∈ G)) ∧
      ∀ᵐ X ∂M.fresh, X ∈ G →
        ∀ (L R : ℝ) (d : Bool → Data) (m : Bool → Counts) (o : Bool → Cut),
        let s := fun k => Refill.trial (d k) (m k) (o k)
        0 < L → 5*L ≤ τ * S.B r →
        (∀ k, Sees (side k X).1 (s k) ∧ Ready S r L τ R (s k) ∧
          Refill.Tests S (d k) (m k) (o k) r D₀ ξ ξ' w) →
        Admitted E Φ S v r D h R (values X) →
        ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal p ≤ κ H ∧
          ∀ a ∈ H, ∀ f : Copies,
          Admitted E Φ S v r D h R (fillAt (Match.hole S r D h) (values X) f) →
          ∀ (k l : Bool) (m' : Counts), let t := Refill.trial (d k) m' (o k)
            t.Valid → t.Quiet →
            Sees (Match.assigned S r D
              (fillAt (Match.hole S r D h) (values (c X a)) f) k l) t →
            let V := windows S r D h w
            V.Fits t ∧ V.Catches t L ∧ Swap.Trial.Arrays V (s l) t ∧
              ∀ J, |t.best J - (s k).best J - σ * S.B r| ≤ S.B r

/-- P:sh-match, L:sh-w2 and L:sh-w3 at one radius, with the book's order:
D₀ and D from the bounds of IV.2, w after ξ, h after ξ'. The errors τ of R1
come after h and before the probability of the additional test. -/
def Matching (M : Swap.Space) (S : Scales) (v : ℝ) : Prop :=
  ∀ E : Match.Bounds, ∃ D₀ D₁ : ℝ, 1 ≤ D₀ ∧ D₀ ≤ D₁ ∧ ∀ D : ℝ, D₁ ≤ D →
  ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ w : ℝ, w ∈ Ioo 0 (1/4) ∧
  ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ ξ → ∃ (Φ : Finset (ℝ × ℝ × ℝ)) (h₀ : ℝ),
    (∀ φ ∈ Φ, 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2) ∧ h₀ ∈ Ioo 0 (1/16) ∧
  ∀ h : ℝ, 0 < h → h ≤ h₀ → ∃ τ : ℝ, 0 < τ ∧
    Originals E Φ S v D w h τ ∧ Changed E Φ M S v D₀ D ξ ξ' w h τ

/-! ### The parts and the assembly -/

/-- Upstream statements, each with its own owner. The last two, for IV.3(1) and IV.2, are stated
here. -/
structure Inputs : Prop where
  laws : AnchorVacancyLaws.{u}
  locality : AnchorVacancyWindows
  mass : AnchorCutMass.{u}
  positive : AnchorPositiveCuts.{u}
  refill : AnchorRefill.{u}
  crossings : AnchorCrossings.{u}
  diameter : DiameterRates.{u}
  shells : TwoCopyShells.{u}

/-- W-A. The two-sided departure clocks with their exchanges and fillings. -/
def ClockSpace : Prop := ∃ M : Swap.Space, M.Law

/-- W-B. W1–W3 from the prescribed crossings D3. -/
def OneRadius : Prop :=
  AnchorCrossings.{u} →
    ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
      ∀ M : Swap.Space, M.Law → Matching M S (g 0)

/-- W-C. The choice of constants, and the passage from one copy and one
radius to the product mass and all radii. -/
def Assembly : Prop :=
  Inputs.{u} → ClockSpace → OneRadius.{u} → Swap.Supplies.{u}

/-- The producer of the exchange input. -/
def FromInputs : Prop := Inputs.{u} → Swap.Supplies.{u}

end SquareMatch

end TetrominoDeposition.Sh

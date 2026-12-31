/-
Le Chen. T:sh-order, I13b–d. L:sh-i13, R2–R4 for the bar. Book, Chapter 20. Adapts
Sh.RefillTarget to the book-unit bar rewards and the I11d count. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsTarget
public import TetrominoDeposition.Sh.UprightInteriorTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped Classical

namespace TetrominoDeposition.Sh.Upright

open Graphical (Counts Clocks good ring Time)
open Shells Cuts
open Anchor (pre)
open Exchange (Cut bulk)
open Shells.Variables (Scales radius)

universe u

namespace Refill

def age (d : Data) (c : Layer) : ℝ := time c + d.H

def band (d : Data) (t R : ℝ) (c : Layer) : Prop :=
  IsLayer none c ∧ |age d c - t| ≤ R

def confined (d : Data) (p : History) (t R : ℝ) (y : ℤ) (w : ℝ) : Prop :=
  ∀ c, band d t R c → |(p.site c : ℝ) - y| ≤ w

/-- Nearest mesh point, ties upwards. All time arguments here are ages. -/
def centre (S : Scales) (o : Cut) (r : ℝ) : Cut :=
  let k : ℤ := ⌈S.W r⌉
  ((⌊(⌊o.1⌋ : ℝ)/(r/8) + 1/2⌋ : ℝ) * (r/8),
    ⌊(o.2 : ℝ)/k + 1/2⌋ * k)

structure Box where
  d : Data
  b : Cut
  r : ℝ
  W : ℝ
  B : ℝ
  D : ℝ

def boxAt (d : Data) (S : Scales) (D : ℝ) (o : Cut) (r : ℝ) : Box :=
  ⟨d, centre S o r, r, S.W r, S.B r, D⟩

namespace Box

variable (Q : Box)

def left : Layer := before (Q.b.1 - 15*Q.r - Q.d.H)
def right : Layer := after (Q.b.1 + 9*Q.r - Q.d.H)

def inside (extra t : ℝ) (x : ℤ) : Prop :=
  |t-Q.b.1| ≤ 6*Q.r ∧ |(x : ℝ) - Q.b.2| ≤ Q.D*Q.W + extra

def point (extra : ℝ) (c : Layer) (x : ℤ) : Prop :=
  IsLayer none c ∧ Q.inside extra (age Q.d c) x

def link (m : Counts) (v C : ℝ) (a : Layer) (x : ℤ) (b : Layer) (y : ℤ) : Prop :=
  ∃ p, path m a b p ∧ p.start = x ∧ p.finish = y ∧ cost v p ≤ C * Q.B ∧
    p.Confined none {i | |(i : ℝ) - Q.b.2| ≤ C * Q.W}

def Links (m : Counts) (v C : ℝ) (p : Bool → History) : Prop :=
  ∀ J c x, Q.point 1 c x →
    Q.link m v C Q.left ((p J).site Q.left) c x ∧
    Q.link m v C c x Q.right ((p J).site Q.right)

/-- Test 2 includes paths that leave the box. -/
def Pass (m : Counts) (v C : ℝ) (p : Bool → History) : Prop :=
  Q.Links m v C p ∧ ∀ a b q, path m a b q →
    ((Q.point 1 a q.start ∧ Q.point 1 b q.finish) ∨
      (a = Q.left ∧ b = Q.right ∧ ∃ J,
        q.start = (p J).site Q.left ∧ q.finish = (p J).site Q.right)) →
    -(C * Q.B) ≤ cost v q

/-- The departure site determines ownership of a ring. The replacement
reads the fresh sample only inside the closed cylinder. -/
def Filled (m fresh m' : Counts) : Prop :=
  good m' ∧ ∀ x t, ring m' x t ↔
    if Q.inside 0 ((Q.d.H : ℝ) - t) x then ring fresh x t else ring m x t

def Fresh (m f : Counts) : Prop :=
  good f ∧ ∀ x y t, Q.inside 0 ((Q.d.H : ℝ) - (t : Time)) x → ring f x t → ¬ring m y t

def Original (o : Cut) (m : Counts) (v D₀ C δ ε : ℝ) (p : Bool → History) : Prop :=
  |o.1-Q.b.1| ≤ Q.r/8 ∧ |(o.2 : ℝ)-Q.b.2| ≤ Q.W ∧
  60*Q.r ≤ o.1 ∧ o.1 + 60*Q.r ≤ Q.d.H ∧
  (∀ J, confined Q.d (p J) o.1 (55*Q.r) o.2 (C*Q.W) ∧
    ∀ a b, band Q.d o.1 (55*Q.r) a → band Q.d o.1 (55*Q.r) b → a ≤ b →
      |cost v ((p J).restrict a b)| ≤ C*Q.B) ∧
  (∀ J q, Q.d.near m J Q.B q →
    confined Q.d q o.1 (8*Q.r) o.2 (D₀*Q.W) →
    ∀ a b, band Q.d o.1 (6.5*Q.r) a → band Q.d o.1 (6.5*Q.r) b →
      |time a-time b| ≤ δ*Q.r → |(q.site a : ℝ) - q.site b| ≤ ε*Q.W)

/-- The original sample is fixed before sampling the second system. -/
def Works {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts)
    (m : Counts) (v C : ℝ) (p : Bool → History) : Prop :=
  ∃ E : Set Ω, MeasurableSet E ∧ 9/10 ≤ P.real E ∧
    ∀ ω ∈ E, Q.Fresh m (N ω) ∧ (∃ m', Q.Filled m (N ω) m') ∧
      ∀ m', Q.Filled m (N ω) m' → Q.Pass m' v C p

end Box

/-- One exceptional event for all eligible cuts. The bounds precede
the small-motion tolerance and the choice of old or fresh paths. -/
def Regular (S : Scales) (v ρ ζ b₀ : ℝ) : Prop :=
  ∀ D₀ e J : ℝ, 1 ≤ D₀ → e ∈ Ioo 0 1 → 0 < J →
    ∃ D C₁ C₂ C₃ : ℝ, 30 ≤ D ∧ 1 ≤ C₁ ∧ C₁+4 ≤ D ∧ D₀+4 ≤ D ∧
      1 ≤ C₂ ∧ C₂ ≤ C₃ ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ K n₀ : ℝ, 0 < δ ∧ 0 < K ∧ 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n → Regime S ρ ζ d →
      ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ K * d.n^(-J) ∧
      ∀ ω ∈ E, good (N ω) ∧ ∀ o ∈ bulk d.n d.H ρ, (d.atCut (N ω) o).Quiet →
        Most ρ d.n e fun j => ∀ p, WitnessPair d (N ω) o (cap b₀ d.n) p →
          let Q := boxAt d S D o (radius j)
          Q.Original o (N ω) v D₀ C₁ δ ε p ∧ Q.Links (N ω) v C₂ p ∧
          Q.Works P N (N ω) v C₃ p

namespace Box

variable (Q : Box)

/-- A4 with centre (u−3r,y) and radius 6r. The marks are u−15r
and u+9r. The early test includes both layers at the first mark.
Cost subtracts one per stay and three quarters per move. -/
def Encounter (S : Scales) (m' : Counts) (v C : ℝ) : Prop :=
  let r := 6*Q.r
  let a := Q.b.1-3*Q.r
  let w := C*S.W r
  let h := C*S.B r
  ∃ p : Bool → History,
    Count.Early (time Q.left) (p false) (p true) ∧
    ∀ J, Q.d.near m' J h (p J) ∧
      confined Q.d (p J) a (8*r) Q.b.2 w ∧
      -h ≤ cost v ((p J).restrict Q.left Q.right) ∧
      ∀ c x, IsLayer none c → age Q.d c ∈ Icc a (a+r) →
        |((x : ℤ) : ℝ)-Q.b.2| ≤ 4*S.W r →
        (∃ q, path m' Q.left c q ∧ q.start = (p J).site Q.left ∧ q.finish = x ∧
          cost v q ≤ h ∧ q.Confined none {i | |(i : ℝ)-Q.b.2| ≤ w}) ∧
        (∃ q, path m' c Q.right q ∧ q.start = x ∧ q.finish = (p J).site Q.right ∧
          cost v q ≤ h ∧ q.Confined none {i | |(i : ℝ)-Q.b.2| ≤ w})

def visits (q : History) : Set Layer :=
  {c | q.On none c ∧ Q.point 0 c (q.site c)}

/-- Keep the incoming departure. Start the retained suffix on the
outer face after any outgoing departure, including at a time boundary. -/
def Keep (m m' : Counts) (C₆ C₇ : ℝ) (p : Bool → History) : Prop :=
  ∀ J q h, Q.d.near m J h q →
    let near := Q.d.near m' J (h + C₆*Q.B)
    let localPart := fun (f : History) a b =>
      (f.restrict a b).Confined none {i | |(i : ℝ)-Q.b.2| ≤ C₇*Q.W}
    (Q.visits q = ∅ → near q) ∧
    ((Q.visits q).Nonempty → ∃ a b, IsLeast (Q.visits q) a ∧ IsGreatest (Q.visits q) b ∧
      let c := after (time b)
      Q.point 1 c (q.site c) ∧
      (∃ f, near f ∧ f.restrict (pre Q.d.H) a = q.restrict (pre Q.d.H) a ∧
        f.restrict Q.right (pre 0) = (p J).restrict Q.right (pre 0) ∧
        localPart f a Q.right) ∧
      (∃ f, near f ∧ f.restrict (pre Q.d.H) Q.left = (p J).restrict (pre Q.d.H) Q.left ∧
        f.restrict c (pre 0) = q.restrict c (pre 0) ∧ localPart f Q.left c))

end Box

/-- The conclusion is deterministic for every passing filling. -/
def Replace (S : Scales) (v ρ ζ b₀ : ℝ) : Prop :=
  ∀ D₀ D C₁ C₂ C₃ : ℝ, 1 ≤ D₀ → 30 ≤ D → 1 ≤ C₁ → 1 ≤ C₂ → C₂ ≤ C₃ →
    ∃ C C₆ C₇ n₀ : ℝ, 10 ≤ C ∧ 0 < C₆ ∧ 0 < C₇ ∧ 1 ≤ n₀ ∧
    ∀ d : Data, n₀ ≤ d.n → Regime S ρ ζ d →
    ∀ m : Counts, good m → ∀ o ∈ bulk d.n d.H ρ, (d.atCut m o).Quiet →
    ∀ p, WitnessPair d m o (cap b₀ d.n) p → ∀ j ∈ scales ρ d.n,
    let Q := boxAt d S D o (radius j)
    ∀ δ ε : ℝ, Q.Original o m v D₀ C₁ δ ε p → Q.Links m v C₂ p →
    ∀ f m', Q.Fresh m f → Q.Filled m f m' → Q.Pass m' v C₃ p →
      Q.Encounter S m' v C ∧ Q.Keep m m' C₆ C₇ p

def Tests (S : Scales) (d : Data) (m : Counts) (o : Cut) (r D₀ ξ ξ' w : ℝ) : Prop :=
  ∀ J, let eligible := fun h p =>
      d.near m J (h*S.B r) p ∧ confined d p o.1 (8*r) o.2 (D₀*S.W r)
    (∀ p q, eligible ξ p → eligible ξ q →
      ∀ a : ℝ, o.1-4*r ≤ a → a+r/16 ≤ o.1+4*r →
        ∃ c, p.MeetsAt q none c ∧ age d c ∈ Ioo a (a+r/16)) ∧
    (∀ p q, eligible ξ' p → eligible ξ' q →
      ∀ c, band d o.1 0 c → |(p.site c : ℝ) - q.site c| ≤ w/10 * S.W r)

/-- One remaining event for both classes. Choose the meeting slack
before the width and the second slack. -/
def Meetings (S : Scales) (ρ ζ b₀ : ℝ) : Prop :=
  ∀ D₀ e : ℝ, 1 ≤ D₀ → e ∈ Ioo 0 1 →
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ w : ℝ, 0 < w →
    ∃ ξ' C c n₀ : ℝ, 0 < ξ' ∧ ξ' ≤ ξ ∧ 0 < C ∧ 0 < c ∧ 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n → Regime S ρ ζ d →
      ∃ E, Retain S ρ b₀ P N d C c E ∧
        ∀ ω ∈ E, ∀ o ∈ bulk d.n d.H ρ, (d.atCut (N ω) o).Quiet →
          (d.atCut (N ω) o).Positive →
          Most ρ d.n e fun j => Tests S d (N ω) o (radius j) D₀ ξ ξ' w

end Refill

end TetrominoDeposition.Sh.Upright

namespace TetrominoDeposition.Sh

open Shells.Variables (Scales)
open Upright.Refill

/-- I13b–d. R3 is deterministic. R4 uses R1–R3 at the same scale,
the same bar speed and the same cap exponent. -/
structure UprightRefill.{u} : Prop where
  regular : UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g → 0 ≤ g 0 →
    Upright.Swaps.Estimates.{u} S (g 0) →
    ∀ ρ ζ b₀ : ℝ, ρ ∈ Ioo 0 (1/2) → 0 < ζ → ζ ≤ ρ → 0 < b₀ →
      Regular.{u} S (g 0) ρ ζ b₀
  replace : UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g → 0 ≤ g 0 →
    ∀ ρ ζ b₀ : ℝ, ρ ∈ Ioo 0 (1/2) → 0 < ζ → ζ ≤ ρ → 0 < b₀ →
      Replace S (g 0) ρ ζ b₀
  meetings : UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g → 0 ≤ g 0 →
    Upright.Counting.Estimate.{u} S (g 0) → Upright.Cylinder.Inside.{u} S →
    ∀ ρ ζ b₀ : ℝ, ρ ∈ Ioo 0 (1/2) → 0 < ζ → ζ ≤ ρ → 0 < b₀ →
      Positive.{u} S ρ ζ b₀ → Regular.{u} S (g 0) ρ ζ b₀ → Replace S (g 0) ρ ζ b₀ →
      Meetings.{u} S ρ ζ b₀

end TetrominoDeposition.Sh

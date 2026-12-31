/-
Le Chen. T:sh-order, I13a. Positive bar cuts and the six options. Book, Chapter 20.
L:sh-i13, R1. Adapts Sh.PositiveCutsTarget to the normalized bar and the B5 option reader.
Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightMassTarget
public import TetrominoDeposition.Sh.UprightWindowsTarget
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Upright

open Graphical (Counts Clocks good)
open Shells Cuts
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre)
open Shells.Variables (Scales radius)

universe u

namespace Refill

def scales (ρ n : ℝ) : Finset ℕ :=
  Finset.Ico ⌈(1-ρ/2) * Real.log n / Real.log 2⌉₊
    (⌊(1-ρ/4) * Real.log n / Real.log 2⌋₊ + 1)

def Most (ρ n e : ℝ) (F : ℕ → Prop) : Prop :=
  let I := scales ρ n
  I.Nonempty ∧ ((I.filter fun j => ¬ F j).card : ℝ) ≤ e * I.card

def cap (b₀ n : ℝ) := Real.log (2+n) ^ b₀

def Regime (S : Scales) (ρ ζ : ℝ) (d : Data) : Prop :=
  d.Allowed S 4 (1/4) ∧ d.LateRegime S ζ ∧ d.a ≤ eta S * ρ / 16

/-- The B4 cap on the common range. -/
def CapBound (S : Scales) (b₀ : ℝ) : Prop :=
  ∀ p J : ℝ, 1 ≤ p → 0 < J →
    OnRange.{u} S 4 (1/4) fun C _ _ P N d => ∀ L : ℝ, cap b₀ d.n ≤ L →
      (∀ᵐ ω ∂P, Integrable (d.removed (N ω) L) (cuts 1 d.H)) ∧
      NormBound P (fun ω => d.loss (N ω) L) p (C * d.n ^ (-J))

/-- Choose one free exponent for the diameter and its exceptional
probability, with polynomial range two and κ = 1/4. -/
def FreeDiameter (S : Scales) (c₁ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, ∀ m : ℕ, ∀ x : Fin m → ℤ,
    (∀ i, |(x i : ℝ)| ≤ T^(2:ℝ)) →
    Priced.Uniform.{u} (C*T^(-c₁))
      (Priced.Wide a T (S.B (T^(3/4:ℝ))) (T^(-c₁)*S.W T) (.free x))

/-- Actual cut coordinates for the B5 reader. -/
def system (d : Data) (m : Counts) (o : Cut) : Exchange.System :=
  ⟨m, full, d.H, d.list, o,
    Insertion.store (Cell.recenter (o.1-d.H) o.2 (0, Cell.fieldOf m full))⟩

def WitnessPair (d : Data) (m : Counts) (o : Cut) (L : ℝ) (p : Bool → History) : Prop :=
  let w := d.atCut m o
  w.Through true L (p true) ∧ w.Through false L (p false) ∧
    ((p true).restrict (pre d.H) (pre w.r)).Apart ((p false).restrict (pre d.H) (pre w.r)) none

def AtCut (opt : ZeroOption) (p : History) (w : ℝ) : Prop :=
  ∀ c, p.On opt c → time c = 0 → |(p.site c : ℝ)| ≤ w

/-- The two best prefixes, with their ordinary optimal continuations,
are fixed before the simultaneous test over all radii and options. -/
def Small (S : Scales) (ρ L ε : ℝ) (d : Data) (m : Counts) (o : Cut) : Prop :=
  let s := system d m o
  Windows.Admissible s ∧ ∃ paths, WitnessPair d m o L paths ∧
    ∀ j ∈ scales ρ d.n, let r := radius j
      L ≤ ε * S.B r ∧
      ∀ opt ∈ sixOptions, ∀ J p c, s.Runs opt J p c →
        c + pay p ≤ Windows.best s J + ε * S.B r ∧
        (Windows.best s J - 5*L ≤ c + pay p → AtCut opt p (ε * S.W r))

variable {Ω : Type u} [MeasurableSpace Ω]

def mass (P : Measure Ω) (N : Ω → Counts) (d : Data) : Measure (Cut × Ω) :=
  ((cuts 1 d.H).prod P).withDensity fun x => ENNReal.ofReal (d.weight (N x.2) x.1)

def Discard (ρ : ℝ) (N : Ω → Counts) (d : Data) (E : Set Ω) :
    Set (Cut × Ω) :=
  {x | x.1 ∉ bulk d.n d.H ρ ∨ x.2 ∉ E ∨ ¬ (d.atCut (N x.2) x.1).Quiet}

def Retain (S : Scales) (ρ b₀ : ℝ) (P : Measure Ω) (N : Ω → Counts)
    (d : Data) (C c : ℝ) (E : Set Ω) : Prop :=
  MeasurableSet E ∧ P.real Eᶜ ≤ C * d.n^(-c) ∧
  mass P N d (Discard ρ N d E) ≤ ENNReal.ofReal (C * d.n^(-c)) ∧
  ∀ ω ∈ E, good (N ω) ∧ ∀ o ∈ bulk d.n d.H ρ,
    (d.atCut (N ω) o).Quiet → (d.atCut (N ω) o).Positive →
    Small S ρ (cap b₀ d.n) (C * d.n^(-c)) d (N ω) o

/-- Actual-cut IV.2 range and motion tests. Quantify over all six
options and include both faces at the two offsets. -/
def Window (S : Scales) (L r Z w h : ℝ) (s : Exchange.System) : Prop :=
  ∀ opt ∈ sixOptions, ∀ J p c, s.Runs opt J p c →
    Windows.best s J - 5*L ≤ c + pay p → AtCut opt p (min 1 (w/2) * S.W r) →
    ∀ a, p.On opt a → |time a| ≤ 8*r →
      |(p.site a : ℝ)| ≤ Z * S.W r ∧
        (|time a| = h*r → |(p.site a : ℝ)| ≤ w * S.W r)

def Rare (ρ K : ℝ) (d : Data) (P : Measure Ω) (F : Set (Cut × Ω)) : Prop :=
  MeasurableSet F ∧ F ⊆ bulk d.n d.H ρ ×ˢ univ ∧
    ∀ o ∈ bulk d.n d.H ρ, P.real {ω | (o,ω) ∈ F} ≤ K * d.n^(-20 : ℝ)

/-- Any measurable test with the fixed-cut estimate can be used,
including tests on a space enlarged with independent auxiliary clocks. -/
def Lift (S : Scales) (ρ ζ : ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ C n₀ : ℝ, 0 < C ∧ 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n → Regime S ρ ζ d →
      (∀ F, Rare ρ K d P F → mass P N d F ≤ ENNReal.ofReal (C * d.n^(-13 : ℝ))) ∧
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
        (M : Ω' → Counts), Clocks Q M → ∀ l : Data, l.n = d.n → l.a = d.a →
        Regime S ρ ζ l → ∀ F : Set ((Cut × Ω) × (Cut × Ω')), MeasurableSet F →
        F ⊆ (bulk d.n d.H ρ ×ˢ univ) ×ˢ (bulk l.n l.H ρ ×ˢ univ) →
        (∀ o ∈ bulk d.n d.H ρ, ∀ o' ∈ bulk l.n l.H ρ,
          (P.prod Q).real {z | ((o,z.1),(o',z.2)) ∈ F} ≤ K * d.n^(-20 : ℝ)) →
        (mass P N d).prod (mass Q M l) F ≤ ENNReal.ofReal (C * d.n^(-7 : ℝ))

/-- E:sh-radii-2 on measurable clock events. -/
def ClockBound (S : Scales) (ρ ζ : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ C n₀ : ℝ, 0 < C ∧ 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n → Regime S ρ ζ d →
      ∀ E : Set Ω, MeasurableSet E →
        mass P N d (univ ×ˢ E) ≤ ENNReal.ofReal (C * d.n^γ * Real.sqrt (P.real E))

def Positive (S : Scales) (ρ ζ b₀ : ℝ) : Prop :=
  (∃ C c n₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n → Regime S ρ ζ d →
        ∃ E, Retain S ρ b₀ P N d C c E) ∧
  (∀ e : ℝ, 0 < e → ∃ Z K : ℝ, 1 ≤ Z ∧ 0 < K ∧
    ∀ w : ℝ, 0 < w → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∃ n₀ : ℝ, 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n → Regime S ρ ζ d →
        ∃ F, Rare ρ K d P F ∧ ∀ o ∈ bulk d.n d.H ρ, ∀ ω, (o,ω) ∉ F →
          good (N ω) → (d.atCut (N ω) o).Quiet →
          Most ρ d.n e fun j => Window S (cap b₀ d.n) (radius j) Z w h (system d (N ω) o)) ∧
  ClockBound.{u} S ρ ζ ∧ Lift.{u} S ρ ζ

end Refill

end TetrominoDeposition.Sh.Upright

namespace TetrominoDeposition.Sh

open Shells.Variables (Scales)
open Upright.Cuts Upright.Refill

/-- R1. Choose the IV.3 exponent and the B4 cap before the tolerances.
No assumptions on selected clocks at a random cut. -/
structure UprightPositiveCuts.{u} : Prop where
  exponent : ∀ S : Scales, Upright.Priced.SmallInterval.{u} S →
    ∃ c₁ : ℝ, 0 < c₁ ∧ FreeDiameter.{u} S c₁
  positive : UprightPaths.{u} → Upright.PriceUnits →
    ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g → Upright.Swaps.Estimates.{u} S (g 0) →
    SizeTails.{u} S → ∀ C₅ P₅ : ℝ, 1 ≤ C₅ → 0 < P₅ →
    GradientBound.{u} S 4 (1/4) C₅ P₅ → MassBound.{u} S 4 (1/4) P₅ →
    ∀ c₁ : ℝ, 0 < c₁ → FreeDiameter.{u} S c₁ →
    ∀ b₀ : ℝ, P₅ < b₀ → CapBound.{u} S b₀ →
    ∀ ρ ζ : ℝ, 0 < ρ → ρ < min (1/2) (2*c₁/3) → 0 < ζ → ζ ≤ ρ →
      Positive.{u} S ρ ζ b₀

end TetrominoDeposition.Sh

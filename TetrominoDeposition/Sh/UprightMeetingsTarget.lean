/-
Le Chen. T:sh-order, I10i. V.2 and V.4 of P:sh-bar-count. Book, Chapters 16 and 20.
Adapts Shells.Selected.Meetings and Common to bar payments. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightDiameterTarget
public import TetrominoDeposition.Sh.UprightExposureTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Upright.Trace

open Graphical (Counts Clocks)
open Cell (AxisZ)
open Shells
open Shells.Variables (Scales)
open Shells.Diameter (slab)

universe u

variable {m : ℕ}

/-- The same contender meets each extreme in every long open interval.
The meeting can occur on either face of a decision. -/
def MeetsOften (T h b : ℝ) (site : Fin m → ℤ) (r : Fin m → ℝ) (X : AxisZ) : Prop :=
  (∀ right, ∃ p, Chosen T site r right X p) ∧
  ∀ p, Near X 0 T (Free site r) b p → ∀ right q, Chosen T site r right X q →
    ∀ x y : ℝ, 0 ≤ x → y ≤ T → h ≤ y-x →
      ∃ c, time c ∈ Ioo x y ∧ p.MeetsAt q none c

/-- Take outer probability on the independent pair of clock samples.
This also covers simultaneous tests over all real offers. -/
def FailureAtMost (δ : ℝ) (E : AxisZ → Prop) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    let f := Cell.stored N (fun _ => full)
    (P.prod P).real {w | ¬ E (Prod.map f f w)} ≤ δ

/-- The list and its arbitrary prices are fixed before the sample. -/
def Frequent (S : Scales) : Prop :=
  ∀ P κ : ℝ, 1 ≤ P → κ ∈ Ioo (0 : ℝ) (1/2) →
    ∃ θ c C : ℝ, 0 < θ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ m : ℕ, 0 < m → ∀ site : Fin m → ℤ, (∀ i, |(site i : ℝ)| ≤ T^P) →
        ∀ r : Fin m → ℝ, FailureAtMost.{u} (C*T^(-c))
          (MeetsOften T (T^(1-θ)) (S.B (T^(1-κ))) site r)

def centre (T : ℝ) := before (0.45*T)

/-- Keep the two exterior histories, the two endpoints and at least
the original payment. Keeping the starting entry keeps its offer. -/
def Reroute (T : ℝ) (X : AxisZ) (p : History) (y : ℤ) : Prop :=
  ∃ q : History, slab 0 T X q ∧ p.start = q.start ∧ p.finish = q.finish ∧
    pay p ≤ pay q ∧ q.site (centre T) = y ∧
    q.restrict (before 0) (before (0.40*T)) = p.restrict (before 0) (before (0.40*T)) ∧
    q.restrict (after (0.49*T)) (after T) = p.restrict (after (0.49*T)) (after T)

def BestFrom (P : History → Prop) (x : ℤ) (h : ℝ) : Prop :=
  IsGreatest {s | ∃ p, P p ∧ p.start = x ∧ pay p = s} h

/-- E:tt-common, including attainment of all three maxima. -/
def ScoreIdentity (T : ℝ) (X : AxisZ) (x y : ℤ) : Prop :=
  ∃ s h : ℝ, IsGreatest {z | ∃ p, Endpoints X none (before 0) (centre T) x y p ∧
    pay p = z} s ∧ BestFrom (fun p => p.Across X none (centre T) (after T)) y h ∧
    BestFrom (slab 0 T X) x (s+h)

def Together (T W b : ℝ) (X : AxisZ) : Prop :=
  ∃ y : ℤ, (∀ x ∈ siteWindow 0 W, ScoreIdentity T X x y) ∧
    ∀ m : ℕ, 0 < m → ∀ site : Fin m → ℤ, (∀ i, site i ∈ siteWindow 0 W) →
    ∀ r : Fin m → ℝ,
      (∀ p, Near X 0 T (Free site r) b p → Reroute T X p y) ∧
      (∃ p, Chosen T site r true X p) ∧
      ∀ p, Chosen T site r true X p → p.site (centre T) = y

/-- One site before all nonempty lists and all their offers. -/
def Common (S : Scales) : Prop :=
  ∀ κ ∈ Ioo (0 : ℝ) (1/2),
    ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      FailureAtMost.{u} (C*T^(-c)) (Together T (S.W (T^(1-κ))) (T^ε))

end TetrominoDeposition.Sh.Upright.Trace

namespace TetrominoDeposition.Sh

open Shells.Variables

/-- V.2 uses V.1 and the free-list diameter. V.4 then uses V.2. -/
structure UprightMeetings.{u} : Prop where
  frequent : UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    Upright.Intervals.{u} S (g 0) → Upright.Priced.SmallInterval.{u} S →
    Upright.Trace.Loss.{u} S (g 0) → Upright.Trace.Winners.{u} →
    Upright.Trace.Frequent.{u} S
  common : UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g → 0 ≤ g 0 →
    Upright.SupportBounds S g → Upright.SlabCosts.{u} S g → Upright.Intervals.{u} S (g 0) →
    Upright.Trace.Frequent.{u} S → Upright.Trace.Common.{u} S

end TetrominoDeposition.Sh

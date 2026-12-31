/-
Le Chen. T:sh-order, I10i V.1. P:sh-bar-count. Book, Chapters 16 and 20. Adapted from
Shells.Selected.{Loss,Observation,Exposure,Meetings}. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosTarget
public import TetrominoDeposition.Shells.Selected.Loss
public import TetrominoDeposition.Shells.Selected.Observation

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Trace

open Cell (AxisZ)
open Graphical (Counts Clocks Time)
open Shells
open Shells.Variables (Scales)
open Shells.Diameter (slab Region)
open Shells.Selected (Short Test SameData)

/-- A deterministic list in backward time, with one offer per entry.
Require an attained finite optimum before measuring slack. -/
def Near (X : AxisZ) (a t : ℝ) (f : Price) (b : ℝ) (p : History) : Prop :=
  slab a t X p ∧ ∃ s M : ℝ, scored f p s ∧
    IsGreatest {u | ∃ q, slab a t X q ∧ scored f q u} M ∧ M - s ≤ b

variable {m : ℕ}

/-- Select one path extreme on every layer of the whole horizon. -/
def Chosen (T : ℝ) (site : Fin m → ℤ) (r : Fin m → ℝ)
    (right : Bool) (X : AxisZ) (p : History) : Prop :=
  let wins := Near X 0 T (Free site r) 0
  wins p ∧ ∀ q, wins q → ∀ c, p.On none c →
    if right then q.site c ≤ p.site c else p.site c ≤ q.site c

/-- SameData includes the initial observed position and each decision
with its time, tag and move, even zero, as well as all exterior clocks. -/
def Observed (T a t : ℝ) (site : Fin m → ℤ) (r : Fin m → ℝ) (right : Bool)
    (A : Set AxisZ) : Prop :=
  MeasurableSet A ∧
  ∀ X Y, RegularAxis X → RegularAxis Y →
  ∀ p q, Chosen T site r right X p → Chosen T site r right Y q →
    SameData a t X Y p q → (X ∈ A ↔ Y ∈ A)

def Passes (v a t : ℝ) (L : Test) (X : AxisZ) (p : History) : Prop :=
  slab a t X p ∧ cost v p ≤ L.cap ∧ ∀ j, p.site (L.cut j) ∈ L.allowed j

def Avoiding (v T a t : ℝ) (site : Fin m → ℤ) (r : Fin m → ℝ)
    (right : Bool) (L : Test) (X : AxisZ) : Prop :=
  ∃ q p : History, Chosen T site r right X q ∧ Passes v a t L X p ∧ p.Apart q none

/-- Each observed label selects a test with deterministic cuts. E tests
the site and cost conditions alone. F also requires disjointness.
The observed events need not cover the space. -/
def Exposure (μ : Measure AxisZ) (v : ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ m : ℕ, 0 < m → ∀ (site : Fin m → ℤ) (r : Fin m → ℝ)
    (right : Bool) (a t : ℝ), 0 ≤ a → 0 ≤ t → a+t ≤ T →
    ∀ (ι : Type) [Countable ι] (L : ι → Test), (∀ i, (L i).fits a t) →
      ∃ E F : ι → Set AxisZ,
        (∀ i, Reads (fun X => ∃ p, Passes v a t (L i) X p) (E i) ∧
          Reads (Avoiding v T a t site r right (L i)) (F i)) ∧
        ∀ A : ι → Set AxisZ, (∀ i, Observed T a t site r right (A i)) →
          Pairwise (fun i j => Disjoint (A i) (A j)) →
          μ (⋃ i, A i ∩ F i) ≤ ∑' i, μ (A i) * μ (E i)

/-- Both extreme winners exist almost surely for each deterministic
list. The comparison uses the same two-sided axis law. -/
def Winners.{u} : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    let f := Cell.stored N (fun _ => full)
    let Q := P.map f
    (∀ T : ℝ, 0 < T → ∀ m : ℕ, 0 < m → ∀ (site : Fin m → ℤ) (r : Fin m → ℝ),
      ∀ᵐ w ∂P.prod P, ∀ right, ∃ p, Chosen T site r right (Prod.map f f w) p) ∧
    ∀ v : ℝ, Exposure (Q.prod Q) v

/-- One finite minimum on each fixed interval and time slab, including
both faces. Its measurable version uses only launches on the slab. -/
def Loss.{u} (S : Scales) (v : ℝ) : Prop :=
  ∃ c C d₀ rate t₁ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧ 0 < rate ∧ S.t₀ ≤ t₁ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      let f := Cell.stored N (fun _ => full)
      let Q := P.map f
      ∀ t : Time, t₁ ≤ (t : ℝ) →
        let X := field N t 0 0
        Integrable X P ∧ c*S.B t ≤ v*t - (∫ ω, X ω ∂P) ∧
        v*t - (∫ ω, X ω ∂P) ≤ C*S.B t ∧
        ∀ a : ℝ, 0 ≤ a → ∀ J : Set ℤ, Short J (d₀*S.W t) →
          ∃ L : AxisZ → ℝ, Measurable L ∧ (Region.mk a (a+t) univ).Local L ∧
            (∀ᵐ w ∂P.prod P, let Y := Prod.map f f w
              IsLeast {x | ∃ p, slab a t Y p ∧ p.start ∈ J ∧ x = cost v p} (L Y)) ∧
            Integrable (fun Y => Real.exp (-rate * L Y / S.B t)) (Q.prod Q) ∧
            (∫ Y, Real.exp (-rate * L Y / S.B t) ∂Q.prod Q) ≤ Real.exp (-c)

end TetrominoDeposition.Sh.Upright.Trace

namespace TetrominoDeposition.Sh

open Shells.Variables

/-- V.1. Exposure uses no scale or moment hypotheses. -/
structure UprightExposure.{u} : Prop where
  loss : UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    Upright.Speed.{u} g → Upright.FlatMoments.{u} → Upright.FixedTails.{u} (g 0) S.B →
    Upright.Preliminary.{u} S.B → Upright.Trace.Loss.{u} S (g 0)
  winners : UprightPaths.{u} → Upright.Trace.Winners.{u}

end TetrominoDeposition.Sh

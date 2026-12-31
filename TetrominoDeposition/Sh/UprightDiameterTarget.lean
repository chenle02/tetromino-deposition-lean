/-
Le Chen. T:sh-order, I10h, IV.3 of P:sh-bar-count. Book, Chapters 16 and 20. Adapts
Shells.Diameter.Lists and Shells.Diameter.Bounds to normalized bar scores. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightForceTarget
public import TetrominoDeposition.Shells.Diameter.Bounds
public import TetrominoDeposition.Cell.HalfSwapLaw

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Priced

open Graphical (Counts Clocks)
open Cell (AxisZ)
open Shells
open Shells.Variables (Scales)
open Shells.Diameter (Layout slab cutExponent)

universe u

/-- Only an attained finite maximum can lie in the score interval
or have contenders. There is one price per entry, including for pairs. -/
def Scores (X : AxisZ) (a T : ℝ) (f : Price) : Set ℝ :=
  {s | ∃ p, slab a T X p ∧ scored f p s}

def Near (X : AxisZ) (a T : ℝ) (f : Price) (b : ℝ) (p : History) : Prop :=
  slab a T X p ∧ ∃ s M : ℝ, scored f p s ∧ IsGreatest (Scores X a T f) M ∧ M - s ≤ b

variable {m : ℕ}

def Hits (a T b : ℝ) (l : Layout m) (r : (Fin m → ℝ) × ℝ) (X : AxisZ) : Prop :=
  ∃ z, IsGreatest (Scores X a T (l.price r.1)) z ∧ z ∈ Icc r.2 (r.2+b)

def WideAt (a T b w : ℝ) (c : Layer) (l : Layout m) (r : Fin m → ℝ) (X : AxisZ) : Prop :=
  let U := Near X a T (l.price r) b
  ∃ p q, U p ∧ U q ∧ p.On none c ∧ q.On none c ∧ w < |(p.site c : ℝ) - q.site c|

def Wide (a T b w : ℝ) (l : Layout m) (r : Fin m → ℝ) (X : AxisZ) : Prop :=
  ∃ c, WideAt a T b w c l r X

/-- The bound precedes the clock model. Read the same measurable
event with fixed prices or with any independent law of the prices.
For Hits the endpoint may be sampled jointly with those prices. -/
def Uniform {R : Type} [MeasurableSpace R] (δ : ℝ) (E : R → AxisZ → Prop) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    let Q := P.map (Cell.stored N (fun _ => full))
    Diameter.Uniform (Q.prod Q) δ E

/-- Both price conventions, with one exponent for both errors and
for the spatial width. Tests at all layers form one bad event. -/
def SmallInterval (S : Scales) : Prop :=
  ∀ P K κ : ℝ, 1 ≤ P → 1 ≤ K → κ ∈ Ioo (0 : ℝ) (1/2) →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      let s := T^(1-κ)
      ∀ a : ℝ, ∀ m : ℕ, ∀ l : Layout m, l.fits (T^P) (K*S.W T) →
        Uniform.{u} (C*T^(-c)) (Hits a T (S.B s) l) ∧
        Uniform.{u} (C*T^(-c)) (Wide a T (S.B s) (T^(-c)*S.W T) l)

/-- One deterministic layer. The duration threshold may depend on M. -/
def PairCut (S : Scales) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ d ∈ Ioo (0 : ℝ) (min S.a (1/4)),
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      let s := T/M
      ∀ a : ℝ, ∀ c ∈ Icc (before a) (after (a+T)), IsLayer none c →
      ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ, (Layout.pairs ends).fits 0 (K*S.W T) →
        Uniform.{u} (C*(M:ℝ)^(-cutExponent S d))
          (WideAt a T (S.B s) ((M:ℝ)^d*S.W s) c (.pairs ends))

/-- All layers, at slack M^(-1/2) times the large scale. -/
def PairLayers (S : Scales) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ ρ δ : ℝ, 0 < ρ → 0 < δ →
    ∀ᶠ M : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      ∀ a : ℝ, ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ,
        (Layout.pairs ends).fits 0 (K*S.W T) →
        Uniform.{u} δ (Wide a T ((M:ℝ)^(-(1:ℝ)/2)*S.B T) (ρ*S.W T) (.pairs ends))

end TetrominoDeposition.Sh.Upright.Priced

namespace TetrominoDeposition.Sh

open Shells.Variables

/-- P:tt-diameter with the payments and scales of P:sh-bar-count. -/
def UprightDiameter.{u} : Prop :=
  UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    Upright.Speed.{u} g → Upright.FixedTails.{u} (g 0) S.B →
    Upright.UniformTilt.{u} S g → Upright.PrescribedBins.{u} S g →
    Upright.Intervals.{u} S (g 0) → Upright.AssociatedClocks.{u} →
    Upright.BoxLaws.{u} → Upright.ForceBounds.{u} S (g 0) →
    Upright.Priced.SmallInterval.{u} S ∧ Upright.Priced.PairCut.{u} S ∧
      Upright.Priced.PairLayers.{u} S

end TetrominoDeposition.Sh

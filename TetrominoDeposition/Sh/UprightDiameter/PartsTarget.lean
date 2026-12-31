/-
Le Chen. I10h IV.3, P:sh-bar-count, Chapter 20. Interfaces adapted from
Shells.Diameter.Panels and Intervals. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightDiameterTarget
public import TetrominoDeposition.Shells.Diameter.Panels

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Priced

open Graphical (Counts Clocks good)
open Cell (AxisZ)
open Shells
open Shells.Variables (Scales)
open Shells.Diameter (Layout slab Region)

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

abbrev sample (N : Ω → Counts) :=
  Prod.map (Cell.stored N (fun _ => full)) (Cell.stored N (fun _ => full))

/-- Translate the part of the two-sided axis ending at any deterministic
time b to the nonpositive clock axis. Both launch channels are retained. -/
def Transport : Prop :=
  UprightPaths.{u} →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ b : ℝ,
    ∃ M : Ω × Ω → Counts, Clocks (P.prod P) M ∧
      ∀ᵐ w ∂P.prod P, good (M w) ∧
        ∀ t : ℝ, t ≤ b → ∀ z, Launch (sample N w) t z ↔
          Launch (Anchor.axis (M w)) (t + -b) z

/-- The single-bin penalty of, with its exponential tail written as a uniform exponential moment.
The error Z can be read in this interval. There is no input about a list of panels. -/
def Bins (P : Measure Ω) (f : Ω → AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∃ τ C t₁ : ℝ, 0 < τ ∧ 0 < C ∧ S.t₀ ≤ t₁ ∧
    ∀ t : ℝ, t₁ ≤ t → ∀ a z : ℝ,
      ∃ Z : AxisZ → ℝ, Measurable Z ∧ (Region.mk a (a+t) univ).Local Z ∧
        Integrable (fun X => Real.exp (τ*Z X)) (P.map f) ∧
        (∫ X, Real.exp (τ*Z X) ∂P.map f) ≤ C ∧
        ∀ᵐ ω ∂P, 0 ≤ Z (f ω) ∧
          ∀ p : History, Diameter.panel a t (f ω) p → (p.start:ℝ) ∈ Ico z (z + S.W t) →
            |(p.displacement:ℝ)| / (2*S.W t) - Z (f ω) ≤ cost v p / S.B t

/-- Every pair in the inner band must connect within the outer one. -/
def Gain (S : Scales) (v a t z A H D : ℝ) (X : AxisZ) : Prop :=
  ∀ i ∈ siteWindow z (A*S.W t), ∀ y ∈ siteWindow z (A*S.W t),
    ∃ p : History, Diameter.panel a t X p ∧ p.start = i ∧ p.finish = y ∧
      p.Confined none (siteWindow z (D*S.W t)) ∧ cost v p ≤ -(H*S.B t)

/-- Only event 1 of the forcing proposition. The lower probability
and radius work at every centre and deterministic translate. -/
def ConfinedGain (μ : Measure AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∀ A H : ℝ, 0 < A → 0 < H → ∃ D p t₁ : ℝ, A < D ∧ 0 < p ∧ S.t₀ ≤ t₁ ∧
    ∀ t : ℝ, t₁ ≤ t → ∀ a z : ℝ,
      let R := Region.mk a (a+t) (siteWindow z (D*S.W t))
      ∃ E : Set AxisZ, Reads (Gain S v a t z A H D) E ∧
        R.Local (fun X => X ∈ E) ∧ R.Increasing E ∧ p ≤ μ.real E

/-- Restrict the ordinary interval lemma to a fixed list over the full
duration and slack b(s). In the pair case use displacement at most
2 K W_T and start radius K W_T. D is the start radius in the free case.
The constants may absorb the enlargement from D to D+K. -/
def Ordinary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (S : Scales) (v : ℝ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ (C : ℝ) (k n : ℕ), 1 ≤ C ∧
    ∀ a T s D y : ℝ, S.t₀ ≤ s → s ≤ T → 1 ≤ D → 1 ≤ y →
      let L := y + Real.log (2+T/s) + Real.log (2+D+K)
      C*L^n ≤ s →
      ∀ m : ℕ, ∀ l : Layout m, l.fits (D*S.W T) (K*S.W T) →
      ∀ r : Fin m → ℝ,
        P.real {ω | ∃ p : History, Near (f ω) a T (l.price r) (S.B s) p ∧
          ¬ Portions S v s (C*L^k) p} ≤ C*Real.exp (-y)

/-- A. One finite panel at deterministic times and one start bin. -/
def BinsFromTails : Prop :=
  Transport.{u} → UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    FixedTails.{u} (g 0) S.B →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → Bins (P.prod P) (sample N) S (g 0)

/-- B. Full interval and deterministic offers in either layout. -/
def OrdinaryFromIntervals : Prop :=
  Transport.{u} → UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    Intervals.{u} S (g 0) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → Ordinary (P.prod P) (sample N) S (g 0)

/-- C. A local increasing event for the confined gain. -/
def GainFromForce : Prop :=
  Transport.{u} → UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    AssociatedClocks.{u} → BoxLaws.{u} → ForceBounds.{u} S (g 0) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      ConfinedGain ((P.prod P).map (sample N)) S (g 0)

/-- D. The three estimates with all final constants before the space.
Only the intermediate panel bounds may depend on the realization. -/
def DiameterFromPanels : Prop :=
  UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      Bins (P.prod P) (sample N) S (g 0) ∧
      Ordinary (P.prod P) (sample N) S (g 0) ∧
      ConfinedGain ((P.prod P).map (sample N)) S (g 0)) →
    SmallInterval.{u} S ∧ PairCut.{u} S ∧ PairLayers.{u} S

def FromParts : Prop :=
  Transport.{u} → BinsFromTails.{u} → OrdinaryFromIntervals.{u} →
    GainFromForce.{u} → DiameterFromPanels.{u} → UprightDiameter.{u}

end TetrominoDeposition.Sh.Upright.Priced

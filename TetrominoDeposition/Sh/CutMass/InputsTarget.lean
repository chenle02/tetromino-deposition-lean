/- Le Chen. V.2 and A3 for square anchors, with the two applications. Book, Chapters 16
and 20. Statements only. -/
module

public import TetrominoDeposition.Sh.CutMass.SuppliesTarget
public import TetrominoDeposition.Sh.AnchorSpatialMomentsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply

open Graphical Shells Anchor
open Shells.Variables (Scales)

universe u

/-- V.2 for one deterministic list. Meetings can use either layer.
The age of the meeting layer c is T plus its time coordinate. -/
def MeetsOften (T : Time) (A : Sources) (s H : ℝ) (n : Counts) : Prop :=
  ∀ p, path n (pre T) (post 0) p →
    (∃ v, fromList A p v ∧ Vacancy.maximum n T A - v ∈ Icc 0 H) →
    ∀ right q, extreme n A (pre T) (post 0) right q →
    ∀ x y : ℝ, 0 ≤ x → y ≤ T → s ≤ y-x →
      ∃ c, time c + T ∈ Ioo x y ∧ p.MeetsAt q none c

/-- P:sh-meetings V.2, quoting P:tt-extreme. Constants precede the list.
Existence of the two extreme winners on good clocks is supplied by S0. -/
def ExtremeMeetings : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Speed.{u} g → S.Physical g →
    ∀ D κ : ℝ, 1 ≤ D → κ ∈ Ioo (0 : ℝ) (1/2) →
      ∃ θ γ C T₀ : ℝ, 0 < θ ∧ 0 < γ ∧ 0 < C ∧ 1 ≤ T₀ ∧
        ∀ T : Time, T₀ ≤ T → ∀ A : Sources, (∀ i, |(A.site i : ℝ)| ≤ (T : ℝ)^D) →
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts), Clocks P N →
            ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ C * (T : ℝ)^(-γ) ∧
              ∀ ω ∈ E, MeetsOften T A ((T : ℝ)^(1-θ)) (S.B ((T : ℝ)^(1-κ))) (N ω)

def SiteFromMeetings : Prop :=
  AnchorSpatialMoments.{u} → ExtremeMeetings.{u} → CommonSite.{u}

namespace Addition

/-- Departure counts in Rζ. Read forward from the lower physical endpoint,
excluding it and including the upper endpoint. Both are deterministic. -/
def clip (T : Time) (z : Point) (r W : ℝ) (n : Counts) : Counts :=
  let lo := T - (z.1+r).toNNReal
  let hi := T - z.1.toNNReal
  fun i t => if |(i : ℝ) - z.2| ≤ 4*W then n i (min (lo+t) hi) - n i lo else 0

/-- A freely timed ordinary segment in the closed band. Equal layers and
the two faces of one decision are allowed. -/
def Segment (T : Time) (z : Point) (b R : ℝ) (n : Counts) (p : History) : Prop :=
  path n p.first p.last p ∧ Span p.first p.last ∧
    z.1 ≤ time p.first + T ∧ time p.last + T ≤ z.1 + b ∧
    ∀ c, p.On none c → |(p.site c : ℝ) - z.2| ≤ R

def gain (v : ℝ) (p : History) : ℝ := pay p - v * (time p.last - time p.first)

/-- The only changed departures lie in the insertion band. -/
def Adds (T : Time) (z : Point) (b W : ℝ) (n n' : Counts) : Prop :=
  (∀ i t, ring n i t → ring n' i t) ∧
  ∀ i t, ring n' i t → ¬ring n i t →
    (T : ℝ) - t ∈ Icc z.1 (z.1+b) ∧ |(i : ℝ) - z.2| ≤ W

/-- A3(1–3). Sharing a key means sharing a departure, even at a stay.
Both paths use the same output clocks. -/
def Controls (T : Time) (z : Point) (v b W H h L : ℝ) (n : Counts) : Prop :=
  (∃ p, Segment T z b (W+1) n p ∧ h ≤ gain v p) ∧
  (∀ p, Segment T z b (3*W) n p → gain v p ≤ L) ∧
  (∀ p q, Segment T z b (3*W) n p → Segment T z b (3*W) n q →
    h-H ≤ gain v p → h-H ≤ gain v q → ¬Disjoint (used n p) (used n q)) ∧
  ∀ p, Segment T z b (3*W) n p → W ≤ |(p.finish : ℝ) - p.start| → gain v p ≤ -4*L

/-- A local test and a randomized addition. The fresh seed has law ν.
The output density bound is unconditional. The success event is a
measurable certificate on the product space. -/
def Experiment (T : Time) (z : Point) (v r W H b h L D ξ : ℝ)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts) : Prop :=
  ∃ G : Set Counts, MeasurableSet G ∧
    P.real {ω | clip T z r W (N ω) ∉ G} ≤ ξ ∧
    ∃ (Y : Type) (_mY : MeasurableSpace Y) (ν : Measure Y), IsProbabilityMeasure ν ∧
      ∃ add : Counts × Y → Counts, Measurable add ∧
        let out := fun w : Ω × Y => N w.1 + add (clip T z r W (N w.1),w.2)
        (∀ᵐ w ∂P.prod ν, good (N w.1) ∧ good (out w) ∧ Adds T z b W (N w.1) (out w)) ∧
        (∀ U : Set Counts, MeasurableSet U →
          (P.prod ν).real (out ⁻¹' U) ≤ D * P.real (N ⁻¹' U)) ∧
        ∃ E : Set (Ω × Y), MeasurableSet E ∧
          (∀ᵐ ω ∂P, clip T z r W (N ω) ∈ G → 1/2 ≤ ν.real {y | (ω,y) ∈ E}) ∧
          ∀ᵐ w ∂P.prod ν, w ∈ E → Controls T z v b W H h L (out w)

end Addition

/-- L:sh-a3, the local forcing conclusion on one square slab.
All thresholds and density bounds are uniform in the centre and horizon. -/
def LocalAddition : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Speed.{u} g → S.Physical g →
    ∀ m ξ : ℝ, 1 ≤ m → 0 < ξ →
      ∃ r₀ D : ℝ, 1 ≤ r₀ ∧ 1 ≤ D ∧ ∀ r : ℝ, r₀ ≤ r →
        ∀ (T : Time) (z : Point), 0 ≤ z.1 → z.1+r ≤ T →
          ∃ b h L : ℝ, 0 < b ∧ b ≤ r/2 ∧ 2*m*S.B r ≤ h ∧ h ≤ L ∧ L ≤ D*S.B r ∧
            ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
              (N : Ω → Counts), Clocks P N →
              Addition.Experiment T z (g 0) r (S.W r) (m*S.B r) b h L D ξ P N

def TestsFromAddition : Prop := LocalAddition.{u} → PackedTests.{u}

end TetrominoDeposition.Sh.Cuts.Parts.Supply

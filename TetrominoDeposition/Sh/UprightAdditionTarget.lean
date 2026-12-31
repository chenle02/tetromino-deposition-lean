/-
Le Chen. T:sh-order, I11c, A3 of P:sh-bar-count. Book, Chapter 20. Adapts
Shells.Common.Requirements, Change and Shared to the two rates of payment. The translated
insertion kernel is the one of Shells.Insertion.Target. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightForceTarget
public import TetrominoDeposition.Sh.UprightFreeTimesTarget
public import TetrominoDeposition.Shells.Common.Change

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Addition

open Cell (AxisZ)
open Graphical (Counts Clocks)
open Shells
open Shells.Variables (Scales)
open Shells.Common (Segment box source single)
open Shells.Insertion (Reader Request Rule Admissible LocalChange FiniteChanges
  Origin localLaw mass changed uniforms)

universe u

/-- Two segments may meet without using the same launch. A stay still
uses the ring at the departure site. Neither endpoint time is fixed. -/
def Requirements (v B W m u y b L h : ℝ) (X : AxisZ) : Prop :=
  (∃ p, Segment u b y (W+1) X p ∧ h ≤ centred v p) ∧
  (∀ p, Segment u b y (3*W) X p → centred v p ≤ L) ∧
  (∀ p q, Segment u b y (3*W) X p → Segment u b y (3*W) X q →
    h-m*B ≤ centred v p → h-m*B ≤ centred v q → ∃ t z, p.Uses t z ∧ q.Uses t z) ∧
  ∀ p, Segment u b y (3*W) X p →
    W ≤ |(p.displacement : ℝ)| → centred v p ≤ -4*L

/-- One system of translated additions. FiniteChanges includes the
conditional output law, independent seeds and the density bound for
a finite compatible subcollection in the presence of exterior data. -/
def Rules {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (μ : Measure AxisZ) (read : Reader) (k : Request → Rule) : Prop :=
  (∀ b : Insertion.Band, 0 < b.span → ∀ o : Origin, μ.map (read b o) = localLaw μ read b) ∧
  (∀ q, Admissible μ read q → LocalChange μ read q (k q)) ∧
  ∀ (I : Type) [Fintype I] (q : I → Request), (∀ i, Admissible μ read (q i)) →
    FiniteChanges P f μ read k q

/-- The same reader for the rate-one bar and all translated boxes. -/
def Kernels (read : Reader) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    let g := Cell.stored N (fun _ => full)
    let Q := P.map g
    ∃ k : Request → Rule, Rules (P.prod P) (Prod.map g g) (Q.prod Q) read k

/-- The input test G uses only the large rectangle. H reads all three
requirements on the output. Only a single central band is changed. -/
def Change {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (μ : Measure AxisZ) (read : Reader) (k : Request → Rule)
    (v r B W m ξ K u y b L h : ℝ) : Prop :=
  ∃ (q : Request) (G H : Set AxisZ),
    q.band.span = b ∧ (q.band.sites : Set ℤ) = siteWindow y W ∧
    Admissible μ read q ∧ K⁻¹ ≤ (mass μ read q).toReal ∧
    LocalChange μ read q (k q) ∧ FiniteChanges P f μ read k (single q) ∧
    MeasurableSet G ∧ (box u y r W).Local (fun X => X ∈ G) ∧ 1-ξ ≤ μ.real G ∧
    Reads (Requirements v B W m u y b L h) H ∧
    (Diameter.Region.mk u (u+b) (siteWindow y (3*W))).Local (fun X => X ∈ H) ∧
    ∀ᵐ ω ∂P, f ω ∈ G →
      1/2 ≤ (uniforms Unit).real {s |
        changed read k (single q) (source u) Finset.univ (f ω,s) ∈ H}

/-- Choose the density constant, band length, height limit and level
before the clock model. The level may depend on the centre. -/
def Shared (read : Reader) (S : Scales) (v : ℝ) : Prop :=
  ∀ m ξ : ℝ, 1 ≤ m → 0 < ξ → ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ r : ℝ in atTop,
    ∃ b L : ℝ, 0 < b ∧ b ≤ r/2 ∧ L ≤ K*S.B r ∧
    ∀ t y : ℝ, ∃ h : ℝ, 2*m*S.B r ≤ h ∧ h ≤ L ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      let g := Cell.stored N (fun _ => full)
      let f := Prod.map g g
      let Q := P.map g
      ∀ k, Rules (P.prod P) f (Q.prod Q) read k →
        Change (P.prod P) f (Q.prod Q) read k v r (S.B r) (S.W r) m ξ K t y b L h

end TetrominoDeposition.Sh.Upright.Addition

namespace TetrominoDeposition.Sh

open Shells Shells.Variables

/-- A3. The kernel is available without assumptions on the scales.
The common-ring estimate uses the probabilistic gain and free times. -/
def UprightAddition.{u} : Prop :=
  ∃ read : Insertion.Reader, Insertion.Extraction read ∧ Upright.Addition.Kernels.{u} read ∧
    (UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
      Upright.Speed.{u} g → Upright.ForceBounds.{u} S (g 0) →
      Upright.FreeTimes.{u} S (g 0) → Upright.Addition.Shared.{u} read S (g 0))

end TetrominoDeposition.Sh

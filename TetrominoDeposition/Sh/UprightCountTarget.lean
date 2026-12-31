/-
Le Chen. T:sh-order, I11d. A4 of P:sh-bar-count. Book, Chapter 20. Adapts
Shells.Count.Witness, Moment and Bound to bar rewards, keeping the original exterior and
conditional moment. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightAdditionTarget
public import TetrominoDeposition.Shells.Count.Moment

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.Counting

open Graphical (Counts Clocks)
open Cell (AxisZ)
open Shells
open Shells.Variables (Scales)
open Shells.Count (Rewards Centre whole Narrow InBox Packed Exterior Tests MeasurableRewards Moment)

universe u

/-- Both face offers are included once. Omitting a site by a bottom
entry excludes it from the set of attainable scores. -/
def Scores (T : ℝ) (X : AxisZ) (b : Rewards) (j : Bool) : Set ℝ :=
  {s | ∃ p, whole T X p ∧ scored (Count.price b j) p s}

def Reached (T : ℝ) (X : AxisZ) (b : Rewards) : Prop :=
  ∀ j, ∃ M, IsGreatest (Scores T X b j) M

def Near (T : ℝ) (X : AxisZ) (b : Rewards) (j : Bool) (h : ℝ) (p : History) : Prop :=
  whole T X p ∧ ∃ s M, scored (Count.price b j) p s ∧ IsGreatest (Scores T X b j) M ∧ M - s ≤ h

def Link (v B W C y : ℝ) (X : AxisZ) (a b : Layer) (i j : ℤ) : Prop :=
  ∃ p, Endpoints X none a b i j p ∧ p.Confined none (siteWindow y (C*W)) ∧ cost v p ≤ C*B

/-- The middle piece has no offers. Its two cuts enclose any endpoint
decisions. Each of the two connecting paths has its own cost bound. -/
def Middle (v r B W C : ℝ) (z : Centre) (X : AxisZ) (p : History) : Prop :=
  let a := before (z.1-2*r)
  let b := after (z.1+2*r)
  centred v (p.restrict a b) ≤ C*B ∧
    ∀ c, IsLayer none c → ∀ i, InBox r W z (time c) i →
      Link v B W C z.2 X a c (p.site a) i ∧ Link v B W C z.2 X c b i (p.site b)

/-- Both histories use the same clocks. Every layer through the
first cut is included in the test for disjointness. -/
def Evidence (v T r B W C : ℝ) (z : Centre) (X : AxisZ) (b : Rewards) : Prop :=
  ∃ p : Bool → History,
    Count.Early (z.1-2*r) (p false) (p true) ∧
    ∀ j, Near T X b j (C*B) (p j) ∧ Narrow r W C z (p j) ∧ Middle v r B W C z X (p j)

/-- Attainment is tested on the two independent clock samples and
the auxiliary variable. The moment uses their measurable record law. -/
def Uniform {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts)
    (v r B W C : ℝ) (p D : ℕ) (K : ℝ≥0∞) (G : Centre → Set AxisZ) : Prop :=
  let f := Cell.stored N (fun _ => full)
  ∀ (Y : Type u) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (T : ℝ) (b : AxisZ × Y → Rewards), MeasurableRewards b →
    ∃ E : Centre → Set (AxisZ × Y),
      (∀ z, MeasurableSet (E z) ∧ ∀ w, RegularAxis w.1 →
        (w ∈ E z ↔ Evidence v T r B W C z w.1 (b w))) ∧
      ∀ (I : Type) [Fintype I] (z : I → Centre), Packed T r W D z → Exterior r W z b →
        (∀ᵐ w ∂(P.prod P).prod ν, let X := Prod.map f f w.1
          Reached T X (b (X,w.2))) →
        Moment (((P.map f).prod (P.map f)).prod ν) r W p K G E z

/-- Choose the local tests before packing. The bound and threshold
are uniform in the horizon, offers, centres, clocks and auxiliary law. -/
def Estimate (S : Scales) (v : ℝ) : Prop :=
  ∀ C : ℝ, 10 ≤ C → ∀ p : ℕ, 0 < p → ∀ ξ : ℝ, 0 < ξ →
    ∃ G : ℝ → Centre → Set AxisZ, ∀ D : ℕ, ∃ K : ℝ≥0∞, K < ∞ ∧
    ∀ᶠ r : ℝ in atTop, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N →
      let Q := P.map (Cell.stored N (fun _ => full))
      let μ := Q.prod Q
      Tests μ r (S.W r) ξ (G r) ∧
        Uniform.{u} P N v r (S.B r) (S.W r) C p D K (G r)

end TetrominoDeposition.Sh.Upright.Counting

namespace TetrominoDeposition.Sh

open Shells Shells.Variables

/-- A4 from A3 with the very same reader and the normalized path interface. -/
def UprightCount.{u} : Prop :=
  UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g → 0 ≤ g 0 →
    ∀ read : Insertion.Reader, Insertion.Extraction read → Upright.Addition.Kernels.{u} read →
    Upright.Addition.Shared.{u} read S (g 0) → Upright.Counting.Estimate.{u} S (g 0)

end TetrominoDeposition.Sh

/-
Le Chen. T:sh-order, I10j. Band weights in P:sh-bar-count V.3. Book, Chapters 16 and 20.
Adapts Shells.Interior.Flow to paid stays and moves. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightForceTarget
public import TetrominoDeposition.Shells.Interior.Flow
public import TetrominoDeposition.Shells.Diameter.Regions

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Upright.Bands

open Graphical (Counts Clocks)
open Cell (AxisZ)
open Shells
open Shells.Diameter (Region)
open Shells.Variables (Scales)

universe u

/-- Both halves of the time line have the rate-one bar clocks. -/
def UnderClocks (A : Measure AxisZ → Prop) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    let Q := P.map (Cell.stored N (fun _ => full))
    A (Q.prod Q)

def Crossing (a b : ℝ) (J : Set ℤ) (X : AxisZ) (p : History) : Prop :=
  p.Across X none (before a) (after b) ∧ p.Confined none J

/-- A finite list encoded by a length and its entries. Each entry
gives time, output-face flag, site and weight. Ignore the tail. -/
abbrev Weights := ℕ × (ℕ → ℝ × Bool × ℤ × ℝ)

def face (W : Weights) (j : ℕ) : Layer :=
  if (W.2 j).2.1 then after (W.2 j).1 else before (W.2 j).1

def site (W : Weights) (j : ℕ) : ℤ := (W.2 j).2.2.1

def weight (W : Weights) (j : ℕ) : ℝ := (W.2 j).2.2.2

def mass (W : Weights) : ℝ := ∑ j ∈ Finset.range W.1, weight W j

/-- Only actual vertices of the closed band. Repeated entries add. -/
def Covers (a b v d : ℝ) (J : Set ℤ) (X : AxisZ) (W : Weights) : Prop :=
  (∀ j < W.1, Interior.Vertex a b J X (face W j) (site W j) ∧ 0 ≤ weight W j) ∧
  ∀ p, Crossing a b J X p → cost v p ≤ d →
    1 ≤ ∑ j ∈ Finset.range W.1, if p.site (face W j) = site W j then weight W j else 0

/-- The rounded flow retains the total cost bound. -/
def Packed (a b v d : ℝ) (J : Set ℤ) (X : AxisZ) (k : ℕ) : Prop :=
  ∃ p : Fin k → History, (∀ j, Crossing a b J X (p j)) ∧
    Pairwise (fun i j => (p i).Apart (p j) none) ∧
    (∑ j, cost v (p j)) ≤ k*d

def Flow : Prop :=
  ∀ X, RegularAxis X → Cutting X →
    ∀ a b : ℝ, a < b → ∀ J : Set ℤ, J.Finite → ∀ v d : ℝ, ∀ k : ℕ, 0 < k →
      (∃ W, Covers a b v d J X W ∧ mass W < k) ∨ Packed a b v d J X k

/-- The same weights serve all error levels and all clock models.
Each deterministic band can be read without any other part of the field. -/
def Estimate (S : Scales) (v : ℝ) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∃ F : ℝ → ℝ → ℤ → AxisZ → Weights,
    (∀ t : ℝ, 0 < t → ∀ a : ℝ, ∀ y : ℤ,
      let J := siteWindow y (D*S.W t)
      let b := a+t/8
      Measurable (F t a y) ∧ (Region.mk a b J).Local (F t a y) ∧
        ∀ X, RegularAxis X → Covers a b v (D*S.B t) J X (F t a y X)) ∧
    ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      ∀ a : ℝ, ∀ y : ℤ, UnderClocks.{u} fun μ =>
        μ.real {X | C < mass (F t a y X)} ≤ ρ

end TetrominoDeposition.Sh.Upright.Bands

namespace TetrominoDeposition.Sh

open Shells.Variables

/-- The deterministic alternative and L:tt-band-weights in bar units. -/
def UprightBands.{u} : Prop :=
  Upright.Bands.Flow ∧
  (UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g → 0 ≤ g 0 →
    Upright.FixedTails.{u} (g 0) S.B → Upright.SupportBounds S g →
    Upright.SlabCosts.{u} S g → Upright.ForceBounds.{u} S (g 0) →
    Upright.Bands.Estimate.{u} S (g 0))

end TetrominoDeposition.Sh

/-
Le Chen. Square V.3 inputs. Fractional covering weights on an outer band, and all-layer
diameter for a finite list of jointly priced pairs. Book, Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorInteriorTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh

open Graphical Shells Anchor
open Shells.Variables (Scales)

universe u

namespace AnchorPanel

/-- Coordinates increase in backward time, from minus physical time to zero.
Each vertex records one of the two ordinary decision layers. -/
abbrev Weights := ℕ × (ℕ → ℝ × Bool × ℤ × ℝ)

def face (W : Weights) (j : ℕ) : Layer :=
  if (W.2 j).2.1 then after (W.2 j).1 else before (W.2 j).1

def site (W : Weights) (j : ℕ) : ℤ := (W.2 j).2.2.1
def weight (W : Weights) (j : ℕ) : ℝ := (W.2 j).2.2.2
def mass (W : Weights) : ℝ := ∑ j ∈ Finset.range W.1, weight W j

def vertex (n : Counts) (a b : ℝ) (J : Set ℤ) (c : Layer) (i : ℤ) : Prop :=
  i ∈ J ∧ (c = before a ∨ c = after b ∨
    ∃ u : Time, -(u:ℝ) ∈ Icc a b ∧ (∃ z ∈ J, ring n z u) ∧ (c = pre u ∨ c = post u))

def Covers (n : Counts) (a b v d : ℝ) (J : Set ℤ) (W : Weights) : Prop :=
  (∀ j < W.1, vertex n a b J (face W j) (site W j) ∧ 0 ≤ weight W j) ∧
  ∀ p, path n (before a) (after b) p → p.Confined none J → Refill.cost v p ≤ d →
    1 ≤ ∑ j ∈ Finset.range W.1, if p.site (face W j) = site W j then weight W j else 0

def Bands (S : Scales) (v : ℝ) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∃ F : ℝ → ℝ → ℤ → Counts → Weights,
    (∀ t a : ℝ, 0 < t → a+t/8 ≤ 0 → ∀ y : ℤ,
      let J := siteWindow y (D*S.W t)
      Measurable (F t a y) ∧
      (∀ m n, good m → good n →
        (∀ z ∈ J, ∀ u : Time, -(u:ℝ) ∈ Icc a (a+t/8) → (ring m z u ↔ ring n z u)) →
        F t a y m = F t a y n) ∧
      ∀ n, good n → Covers n a (a+t/8) v (D*S.B t) J (F t a y n)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      ∀ a : ℝ, a+t/8 ≤ 0 → ∀ y : ℤ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → P.real {ω | C < mass (F t a y (N ω))} ≤ ε

variable {m : ℕ}

/-- The two endpoints share one price. Every listed index is an option,
including coincident endpoints or a duplicate entry. -/
def Priced (n : Counts) (a T : ℝ) (ends : Fin m → ℤ × ℤ) (r : Fin m → ℝ)
    (p : History) (x : ℝ) : Prop :=
  path n (before a) (after (a+T)) p ∧
    ∃ i, (p.start,p.finish) = ends i ∧ x = r i + pay p

def Near (n : Counts) (a T : ℝ) (ends : Fin m → ℤ × ℤ) (r : Fin m → ℝ)
    (b : ℝ) (p : History) : Prop :=
  ∃ x M, Priced n a T ends r p x ∧ IsGreatest {y | ∃ q, Priced n a T ends r q y} M ∧
    M-x ≤ b

def Wide (n : Counts) (a T b w : ℝ) (ends : Fin m → ℤ × ℤ) (r : Fin m → ℝ) : Prop :=
  ∃ p q c, Near n a T ends r b p ∧ Near n a T ends r b q ∧
    p.On none c ∧ q.On none c ∧ w < |(p.site c:ℝ)-q.site c|

/-- Fixed-ratio all-layer bound. One measurable reader handles all
prices, including arbitrary independent joint laws of the coordinates. -/
def PairLayers (S : Scales) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ ρ δ : ℝ, 0 < ρ → 0 < δ →
    ∀ᶠ M : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      ∀ a : ℝ, a+T ≤ 0 → ∀ y : ℤ, ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ,
        (∀ i, |((ends i).1:ℝ)-y| ≤ K*S.W T ∧ |((ends i).2:ℝ)-y| ≤ K*S.W T) →
        ∃ E : Set ((Fin m → ℝ) × Counts), MeasurableSet E ∧
          (∀ n, good n → ∀ r, (r,n) ∈ E ↔
            Wide n a T ((M:ℝ)^(-(1:ℝ)/2)*S.B T) (ρ*S.W T) ends r) ∧
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts), Clocks P N →
            (∀ r, P.real {ω | (r,N ω) ∈ E} ≤ δ) ∧
            ∀ ν : Measure (Fin m → ℝ), IsProbabilityMeasure ν →
              (ν.prod P).real {x | (x.1,N x.2) ∈ E} ≤ δ

end AnchorPanel

def AnchorBandWeights : Prop :=
  ∀ g S, Cuts.Speed.{u} g → Shells.Variables.Scales.Physical S g →
    AnchorPanel.Bands.{u} S (g 0)

def AnchorPairLayers : Prop :=
  ∀ g S, Cuts.Speed.{u} g → Shells.Variables.Scales.Physical S g →
    AnchorPanel.PairLayers.{u} S

end TetrominoDeposition.Sh

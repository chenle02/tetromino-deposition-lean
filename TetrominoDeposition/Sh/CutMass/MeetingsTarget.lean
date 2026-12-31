/- Le Chen. V.2. Square inputs and implications. Book, Chapters 16 and 20. Statements
only. -/
module

public import TetrominoDeposition.Sh.CutMass.InputsTarget
public import TetrominoDeposition.Sh.AnchorSlabCostsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Sh.SlabCost (cost)

universe u

/-- Slack includes the chosen offer, with all ties allowed. -/
def Near (T : Time) (A : Sources) (H : ℝ) (n : Counts) (p : History) : Prop :=
  path n (pre T) (post 0) p ∧
    ∃ v, fromList A p v ∧ Vacancy.maximum n T A - v ∈ Icc 0 H

/-- IV.3, free case. One event covers all contenders and layers of one list. -/
def FreeDiameter : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Speed.{u} g → S.Physical g →
    ∀ D κ : ℝ, 1 ≤ D → κ ∈ Ioo (0 : ℝ) (1/2) →
      ∃ δ C T₀ : ℝ, 0 < δ ∧ 0 < C ∧ 1 ≤ T₀ ∧
        ∀ T : Time, T₀ ≤ T → ∀ A : Sources, (∀ i, |(A.site i : ℝ)| ≤ (T : ℝ)^D) →
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts), Clocks P N →
            ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ C * (T : ℝ)^(-δ) ∧
              ∀ ω ∈ E, let near := Near T A (S.B ((T : ℝ)^(1-κ))) (N ω)
                ∀ p q, near p → near q → ∀ c, p.On none c →
                  |(p.site c : ℝ) - q.site c| ≤ (T : ℝ)^(-δ) * S.W T

/-- The upper cost from A1 on sufficiently long pieces. The power ε can be arbitrarily small and
absorbs the polylogarithm of D. -/
def PieceCosts : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Speed.{u} g → S.Physical g →
    ∀ D κ ε : ℝ, 1 ≤ D → κ ∈ Ioo (0 : ℝ) (1/2) → 0 < ε →
      ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
        ∀ T : Time, T₀ ≤ T → ∀ A : Sources, (∀ i, |(A.site i : ℝ)| ≤ (T : ℝ)^D) →
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts), Clocks P N →
            ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ C * (T : ℝ)^(-(4:ℝ)) ∧
              ∀ ω ∈ E, ∀ p, Near T A (S.B ((T : ℝ)^(1-κ))) (N ω) p →
                ∀ a b, p.On none a → p.On none b → (T : ℝ)^(1-κ) ≤ time b - time a →
                  cost (g 0) (p.restrict a b) ≤ (T : ℝ)^ε * S.B (time b - time a)

/-- III.3 supplies costs for fixed endpoints, while the free motion
estimate supplies the displacement needed to use those costs. -/
def CostsFromSlab : Prop :=
  AnchorSlabCosts.{u} → FreeMotion.{u} → PieceCosts.{u}

/-- A panel starts on the pre-face at axis time a and ends on the
pre-face at a+r. It reads physical increments on (−a−r,−a]. -/
def panel (a r : ℝ) (n : Counts) : Counts :=
  let lo := (-(a+r)).toNNReal
  let hi := (-a).toNNReal
  fun i t => n i (min (lo+t) hi) - n i lo

/-- V.1, E:tt-loss for the intervals centred at integer sites used here.
The radius is half the permitted diameter. -/
def BinLoss : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Speed.{u} g → S.Physical g →
    ∃ k d rate r₀ : ℝ, 0 < k ∧ 0 < d ∧ 0 < rate ∧ 1 ≤ r₀ ∧
      ∀ r : ℝ, r₀ ≤ r → ∀ a : ℝ, a+r ≤ 0 → ∀ i : ℤ,
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          ∃ L : Counts → ℝ, Measurable L ∧
            (∀ᵐ ω ∂P, IsLeast {x | ∃ p, path (N ω) (before a) (before (a+r)) p ∧
              |(p.start : ℝ) - i| ≤ d * S.W r ∧ x = cost (g 0) p} (L (panel a r (N ω)))) ∧
            let f := fun ω => Real.exp (-rate * L (panel a r (N ω)) / S.B r)
            Integrable f P ∧ (∫ ω, f ω ∂P) ≤ Real.exp (-k)

def front (a r : ℝ) {m : ℕ} (i : Fin m) := before (a+(i.val:ℝ)*r)

/-- The fresh test on m consecutive panels. No disjointness or
near-optimality is imposed on the witness. -/
def Test (v a r W H : ℝ) {m : ℕ} (centres : Fin m → ℤ) (n : Counts) (p : History) : Prop :=
  path n (before a) (before (a+m*r)) p ∧ cost v p ≤ H ∧
    ∀ i, |(p.site (front a r i) : ℝ) - centres i| ≤ W

/-- The selected extreme supplies the centres. Avoidance is on every
common layer, including both specified ends of the piece. -/
def Avoid (v a r W H : ℝ) (m : ℕ) (T : Time) (A : Sources) (right : Bool) (n : Counts) : Prop :=
  ∃ q p, extreme n A (pre T) (post 0) right q ∧
    Test v a r W H (fun i : Fin m => q.site (front a r i)) n p ∧ p.Apart q none

/-- V.1, the uniform-bound consequence of L:tt-expose for panel tests.
The bound holds for all deterministic centre lists on fresh clocks.
Selection on the left or right uses the original list and its offers. -/
def PanelExposure : Prop :=
  ∀ (T : Time), 0 < T → ∀ (A : Sources) (right : Bool) (m : ℕ), 0 < m →
    ∀ a r v W H : ℝ, 0 < r → -(T : ℝ) ≤ a → a+m*r ≤ 0 → 0 ≤ W →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ β : ℝ, 0 ≤ β →
        (∀ centres : Fin m → ℤ, P.real {ω | ∃ p, Test v a r W H centres (N ω) p} ≤ β) →
          P.real {ω | Avoid v a r W H m T A right (N ω)} ≤ β

/-- V.2 with the conclusion, with no extra input from a conditional count or an interior meeting
theorem. -/
def FromParts : Prop :=
  FreeDiameter.{u} → PieceCosts.{u} → BinLoss.{u} → PanelExposure.{u} → ExtremeMeetings.{u}

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings

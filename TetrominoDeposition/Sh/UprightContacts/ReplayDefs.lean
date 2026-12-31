/-
Le Chen. I5. Cost of the last local failure at an integer price. Book, Chapter 20.
Adapted from Q7.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.IntegerDefs
public import TetrominoDeposition.Sh.UprightContacts.LocalTests
public import TetrominoDeposition.Cell.RedrawTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright

open Graphical IntegerContacts
open Cell (ClockField fieldOf)
open Cell.Redraw (TestList gate failed)

universe u

/-- At a single price and cut retain the same prefix event G on both sides.
The current price is fixed, but the earlier time integral sums all prices.
The dyadic tests at i are fixed before the field. -/
def ReplayEstimate : Prop :=
  ∀ ω : ℝ, 0 < ω → ω < 1 → ∀ c₀ K c : ℝ, 0 < c₀ → 1 ≤ K → 0 < c →
    ∃ J D c' : ℝ, 1 ≤ J ∧ 1 ≤ D ∧ 1 / c₀ ≤ D ∧ 0 < c' ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      ∀ t s : Time, 0 < s → s ≤ t → ∀ A B : Sources, Separated A B →
      ∀ (a i : ℤ) (k : ℕ) (h : ℝ), 1 ≤ h →
      ∀ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField),
        TestList P N (fun _ => full) s i ω c₀ K c h lev u z (fun _ => univ) F →
        ∀ G : Set ClockField, MeasurableSet G →
          let W := fun (x : ℝ) (n : Counts) =>
            {v | Contact n t v A B a x}.indicator (fun v =>
              (∑' b : ℤ, ∫⁻ r in Ioc (v : ℝ) (t : ℝ),
                {y : ℝ | Contact n t y.toNNReal A B b x}.indicator
                  (fun _ => (1 : ℝ≥0∞)) r) ^ k) s
          let H := gate N (fun _ => full) s G
          let E := {p | fieldOf (N p) full ∈ failed s (fun _ => univ) F}
          (∫⁻ p in H ∩ E, W h (N p) ∂P) ≤
            ∑' j : ℕ, if h ≤ D * 2^j then
              ENNReal.ofReal (J * Real.exp (-c' * ((2 : ℝ)^j)^(1-ω))) *
                (∫⁻ p in H, W (D * 2^j) (N p) ∂P) else 0

/-- The spatial tests suffice to estimate the loss on replay. -/
def ReplayEstimateSupply : Prop :=
  BarSpatial.{u} → ReplayEstimate.{u}

end TetrominoDeposition.Sh.Upright

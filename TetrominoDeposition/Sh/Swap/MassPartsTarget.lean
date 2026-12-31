/- Le Chen. J3, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Swap.MassTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

universe u

namespace Supply

/-- One row of the ordered table after discarding the two ends, the
spatial exterior and the part above the cap. -/
def Row (z : Ordered.Totals) (S R : ℝ) : Prop :=
  0 ≤ z.bulkX ∧ 0 ≤ z.bulkY ∧ z.bulkX ≤ z.x ∧ z.bulkY ≤ z.y ∧
  z.x + z.y ≤ S ∧ z.x - z.bulkX + (z.y - z.bulkY) ≤ R

/-- J3-A. B4 with the actual cap rate. The loss exponent is independent
of the exponent chosen later to bound the total. -/
def OneCopy : Prop :=
  AnchorCutMass.{u} → AnchorVacancyLaws.{u} →
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    ∀ c₁ b₀ ρ ζ a : ℝ, Rates.{u} S c₁ b₀ → Range S c₁ ρ ζ a →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ l : Ordered.Offers,
          l.allowed n (S.W n) a →
          Row (table P N b₀ n (horizon ζ n) ρ l) ((n:ℝ)^ε) ((n:ℝ)^(-δ))

/-- The integrals used by the weighted changes and the signed cancellation. -/
def Regular (t : Trial) : Prop :=
  IsFiniteMeasure t.volume ∧
  (∀ᵐ x ∂t.law, ∀ k, 0 ≤ (t.weights x k).1 ∧ 0 ≤ (t.weights x k).2) ∧
  Integrable (Ordered.mass t.weights) t.law ∧ Integrable (Ordered.signed t.weights) t.law

/-- J3-B. The ordered sign is false then true. Each factor on the right
is computed on the arbitrary realization in the statement of Estimate. -/
def TwoCopies : Prop :=
  AnchorVacancyLaws.{u} → ∀ (t : Trial), t.M.Law → 0 < t.T → 0 < t.L → t.Allowed →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      let z := table P N t.B.b₀ t.n t.T t.B.ρ (t.lists false)
      let w := table P N t.B.b₀ t.n t.T t.B.ρ (t.lists true)
      Regular t ∧
      (∫ x, Ordered.mass t.weights x ∂t.law) =
        (z.bulkX + z.bulkY) * (w.bulkX + w.bulkY) ∧
      (∫ x, Ordered.signed t.weights x ∂t.law) =
        z.bulkX * w.bulkY - z.bulkY * w.bulkX

/-- J3-C. A single positive exponent after choosing the change constants
and the restoration exponent. The law retains the full bulk volume. -/
def Selection : Prop :=
  ∀ (B : Setting) (M : Space) (g : ℝ → ℝ), B.S.Physical g → M.Law → B.Geometry →
    B.ShellInput M → 0 < B.b₀ → B.ρ ∈ Ioo 0 (1/2) → B.ζ ∈ Ioc 0 B.ρ →
    B.Creation M → ∀ δ : ℝ, 0 < δ →
    ∃ γ : ℝ, 0 < γ ∧ 4*γ ≤ δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ l : Bool → Ordered.Offers, let t : Trial := ⟨B,M,n,l⟩
      t.Allowed → Regular t →
      (∫ x, Ordered.mass t.weights x ∂t.law) ≤ ((n:ℝ)^γ)^2 →
        |∫ x, Ordered.signed t.weights x ∂t.law| ≤ 16 * (n:ℝ)^(-γ)

/-- J3-D. J1 and J2 are internal to this step. -/
def Assembly : Prop :=
  OneCopy.{u} → TwoCopies.{u} → Selection → FromSupplier.{u}

end Supply

end TetrominoDeposition.Sh.Swap

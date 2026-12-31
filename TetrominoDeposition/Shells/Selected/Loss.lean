/-
Le Chen. Mean deficit and strict exponential loss from a short interval. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Heights

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

def Short (J : Set ℤ) (w : ℝ) : Prop :=
  J.Nonempty ∧ J.Finite ∧ OrdConnected J ∧
    ∀ i ∈ J, ∀ j ∈ J, |(i:ℝ)-j| ≤ w

/-- Keep a local real version of the minimum for later applications
on successive panels. The minimum is finite and attained. -/
def Loss (P : Measure Ω) (X : ℝ → Ω → ℝ) (R : Measure Ω') (f : Ω' → AxisZ)
    (S : Scales) (v : ℝ) : Prop :=
  let μ := R.map f
  ∃ c C d₀ rate : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧ 0 < rate ∧
    ∀ᶠ t : ℝ in atTop,
      (c*S.B t ≤ v*t - (∫ ω, X t ω ∂P) ∧ v*t - (∫ ω, X t ω ∂P) ≤ C*S.B t) ∧
      ∀ a : ℝ, 0 ≤ a → ∀ J : Set ℤ, Short J (d₀*S.W t) →
        ∃ L : AxisZ → ℝ, Measurable L ∧ (Diameter.Region.mk a (a+t) univ).Local L ∧
          (∀ᵐ ω ∂R, LeastCost (fun p => slab a t (f ω) p ∧ p.start ∈ J)
            v ↑(L (f ω))) ∧
          Integrable (fun Y => Real.exp (-rate * L Y / S.B t)) μ ∧
          (∫ Y, Real.exp (-rate * L Y / S.B t) ∂μ) ≤ Real.exp (-c)

end TetrominoDeposition.Shells.Selected

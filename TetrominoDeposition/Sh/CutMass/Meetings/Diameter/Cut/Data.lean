/- Le Chen. IV.3. Square decisions pay one for every step. Adapted from this repository's
Shells/Diameter. Source modules: Panels, Data. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Scores
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Ramp.Cut

open Shells hiding Scores Contender Maximum Attained
open Cell (AxisZ)
open Shells.Variables (Scales)
open Anchor (pay)
open Refill (cost)
open Shells.Diameter (Layout Region ClockLaw panel slab site_finite)

universe u

section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The single-bin penalty of, with its exponential tail written as a uniform exponential moment.
The error Z can be read in this interval. There is no input about a list of panels. -/
def Bins (P : Measure Ω) (f : Ω → AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∃ τ C t₁ : ℝ, 0 < τ ∧ 0 < C ∧ S.t₀ ≤ t₁ ∧
    ∀ t : ℝ, t₁ ≤ t → ∀ a z : ℝ,
      ∃ Z : AxisZ → ℝ, Measurable Z ∧ (Region.mk a (a+t) univ).Local Z ∧
        Integrable (fun X => Real.exp (τ*Z X)) (P.map f) ∧
        (∫ X, Real.exp (τ*Z X) ∂P.map f) ≤ C ∧
        ∀ᵐ ω ∂P, 0 ≤ Z (f ω) ∧
          ∀ p : History, panel a t (f ω) p → (p.start:ℝ) ∈ Ico z (z + S.W t) →
            |(p.displacement:ℝ)| / (2*S.W t) - Z (f ω) ≤ cost v p / S.B t

end

def SuccessLaw (μ : Measure AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∀ A H : ℝ, 0 < A → 0 < H → ∃ D p t₁ : ℝ, A < D ∧ 0 < p ∧ S.t₀ ≤ t₁ ∧
    ∀ t : ℝ, t₁ ≤ t → ∀ a z : ℝ,
      let R := Region.mk a (a+t) (siteWindow z (D*S.W t))
      ∃ E : Set AxisZ, Reads (Gain S v a t z A H D) E ∧
        R.Local (fun X => X ∈ E) ∧ R.Increasing E ∧ p ≤ μ.real E

structure Data (Ω : Type u) [MeasurableSpace Ω] where
  law : Measure Ω
  prob : IsProbabilityMeasure law
  read : Ω → AxisZ
  meas : Measurable read
  vel : ℝ → ℝ
  S : Scales
  physical : S.Physical vel
  clocks : ClockLaw (law.map read)
  gain : SuccessLaw (law.map read) S (vel 0)
  bins : Bins law read S (vel 0)
  support : ∀ᵐ ω ∂law, RegularAxis (read ω) ∧ FiniteSearch (read ω)
  cut : ∀ X, RegularAxis X → Cutting X

namespace Data

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)

attribute [instance] prob

abbrev v : ℝ := D.vel 0
abbrev μ := D.law.map D.read
abbrev B : ℝ → ℝ := D.S.B
abbrev W : ℝ → ℝ := D.S.W

instance : IsProbabilityMeasure D.μ := (Measure.isProbabilityMeasure_map_iff D.meas.aemeasurable).mpr inferInstance

lemma transport {E : Set AxisZ} (h : MeasurableSet E) :
    D.μ.real E = D.law.real {ω | D.read ω ∈ E} :=
  congrArg ENNReal.toReal (Measure.map_apply D.meas h)

end Data

end TetrominoDeposition.Sh.Ramp.Cut

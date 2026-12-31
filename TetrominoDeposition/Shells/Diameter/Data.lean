/-
Le Chen. The sampled record and its stored law. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

universe u

/-- A pair of samples and the line estimates on it. The proof uses
only the cutting and search parts of the S0 supplier boundary. -/
structure Data (Ω : Type u) [MeasurableSpace Ω] where
  law : Measure Ω
  prob : IsProbabilityMeasure law
  read : Ω → AxisZ
  meas : Measurable read
  vel : ℝ → ℝ
  S : Scales
  input : Inputs law read S vel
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

lemma physical : D.S.Physical D.vel := D.input.physical
lemma clocks : ClockLaw D.μ := D.input.clocks
lemma gain : ConfinedGain D.μ D.S D.v := D.input.gain
lemma ordinary : Ordinary D.law D.read D.S D.v := D.input.ordinary
lemma bins : Bins D.law D.read D.S D.v := D.input.bins

end Data

end TetrominoDeposition.Shells.Diameter

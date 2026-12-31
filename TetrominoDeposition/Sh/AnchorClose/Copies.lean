/- Le Chen. V.3. Product readout of the sampled axes. Book, Chapters 16 and 20. Adapted from
Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.AnchorClose.World

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.SquareClose
open Shells Shells.Interior
open Cell (AxisZ Tag)
open Shells.Diameter (panel slab)
open Shells.Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω] (D : World Ω)

abbrev readout (ω : Ω × Ω) := (D.read ω.1,D.read ω.2)

lemma pair_map : MeasurePreserving (readout D) (D.law.prod D.law) (D.μ.prod D.μ) :=
  (show MeasurePreserving D.read D.law D.μ from ⟨D.meas,rfl⟩).prod
    (show MeasurePreserving D.read D.law D.μ from ⟨D.meas,rfl⟩)

lemma pair_support : ∀ᵐ ω ∂D.law.prod D.law,
    RegularAxis (D.read ω.1) ∧ RegularAxis (D.read ω.2) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae D.support,
    Measure.quasiMeasurePreserving_snd.ae D.support] with ω h₁ h₂ using ⟨h₁.1,h₂.1⟩

end TetrominoDeposition.Sh.SquareClose

/- Le Chen. IV.3. The square comparison at a fixed cut. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Axis
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.AtCut
public import TetrominoDeposition.Shells.LineInput.Product
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Ramp

open Graphical Shells
open Shells.Variables (Scales)

universe u

/-- Populate the comparison on the same two samples as the application.
The power loss for ordinary intervals is applied separately to each list. -/
def Cut.fromFilm (tails : AnchorInverseScale.{u}) (gain : ConfinedGain.{u})
    {g : ℝ → ℝ} {S : Scales} (hg : Cuts.Speed.{u} g) (hs : S.Physical g)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) : Cut.Data (Ω × Ω) := by
  let f := Amplify.film N
  have hm := Cell.all_true (physicalInputs Ω P N hn (10,false) (Or.inl rfl))
  have hf : Measurable f := Cell.stored_meas hm
  refine ⟨P.prod P,inferInstance,Prod.map f f,hf.prodMap hf,g,S,hs,?_,?_,
    Cut.inverse_bins tails hn hg hs,LineInput.stored_pair hm,
    fun X _ => CuttingPlanarity.cutting X⟩
  · exact clockLawSupply axisShift 1 Ω P N (fun _ => full) hm
  · rw [← Measure.map_prod_map _ _ hf hf]
    exact gain g S hg hs Ω P N hn

theorem fixedCutFromInputs : FixedCutFromInputs.{u} := by
  intro tails gain g S hg hs d J K hd hJ _ Ω _ P _ N hn f F
  let D := Cut.fromFilm tails gain hg hs hn
  obtain ⟨C⟩ := D.has_choice
  have hp := C.p_pos
  refine ⟨1+24/C.p,C.t₀,by positivity,C.t_ge,?_⟩
  filter_upwards [C.large hd hJ K] with M hM
  intro s hs' a c hc hl n l hfit r ho
  exact Cut.at_cut D hd hJ (hM s hs') hc hl hfit r none ho

theorem fixedCut (tails : AnchorInverseScale.{u}) (gain : ConfinedGain.{u}) :
    FixedCut.{u} := fixedCutFromInputs tails gain

end TetrominoDeposition.Sh.Ramp

/-
Le Chen. Conditional loss, observing a winner, frequent meetings and a common site. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Target
public import TetrominoDeposition.Shells.Selected.Deficit
public import TetrominoDeposition.Shells.Selected.Expose
public import TetrominoDeposition.Shells.Selected.Panel
public import TetrominoDeposition.Shells.Selected.ClusterFrequent
public import TetrominoDeposition.Shells.Selected.RallyCommon
public import TetrominoDeposition.Shells.Diameter.Proof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

universe u

/-- The selected-winner conclusions, conditional on the line inputs,
physical comparison, local score laws and oscillation. -/
theorem conditionalSelected : ConditionalSelected.{u} := by
  intro hline α hα Ω _ P _ N B hcl g f R μ v X S hin hfix hh
  have hg := Cell.stored_meas hcl
  have hf : Measurable f := hg.prodMap hg
  have hμ : R.map f = μ := (Measure.map_prod_map P P hg hg).symm
  let D : Diameter.Data (Ω × Ω) := {
    law := R
    prob := inferInstance
    read := f
    meas := hf
    vel := v
    S := S
    input := hin
    support := hline.2.2 α hα Ω P N B hcl
    cut := fun Z hZ => (hline.2.1 Z hZ).1 }
  have hl := loss hcl hf hin.physical hin.bins hfix hh
  have he := exposure hcl D.cut (v 0)
  have hm : MissBound D := missBound D hl (by change Exposure (R.map f) (v 0); rwa [hμ])
  have hu := frequent D hm fun p κ hp hk => by
    change Diameter.SmallInterval (R.map f) S p 1 κ
    rw [hμ]
    exact (Diameter.conditionalDiameter hline α hα Ω P N B hcl S hin p 1 κ hp le_rfl hk).1
  exact ⟨hl,selection hh D.support hline.2.1,he,hu,
    common hf hh D.support hline.2.1 hin.physical hu⟩

end TetrominoDeposition.Shells.Selected

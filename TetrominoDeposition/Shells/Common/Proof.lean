/-
Le Chen. A common launch under the two obligations. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.DrawProof
public import TetrominoDeposition.Cell.IntegerSpeed
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

universe u

lemma shared {Ω : Type*} [MeasurableSpace Ω] {D : Supply Ω}
    {read : Insertion.Reader} {k : Insertion.Request → Insertion.Rule}
    (R : Rules D read k) :
    Shared D.P D.f D.μ D.S (D.v 0) := by
  refine ⟨read,k,R.extract,?_⟩
  intro m ξ hm hξ
  obtain ⟨K,hK,h⟩ := select_levels D hm hξ
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with r hr
  obtain ⟨hw,hB,b,L,hb,ht,hL,he⟩ := hr
  refine ⟨b,L,hb,ht,hL,?_⟩
  intro t y
  obtain ⟨x,hx,hl,hfit⟩ := he t y
  exact ⟨x,hx,hl,change_at R hb ht hw hm hB hK hx hl hfit⟩

/-- Conditional on the ordinary supplies, the free-time moment
and the full translated insertion statement. -/
theorem conditionalCommon : ConditionalCommon.{u} := by
  intro hc hline hi α hα Ω _ P _ N B hcl g f R Q μ v S h hclock hgain hcost hfree
  obtain ⟨read,hex,hins⟩ := hi
  obtain ⟨hlaw,k,hk,hf⟩ := hins α hα Ω P N B hcl
  have hm := Cell.stored_meas hcl
  have hpres : MeasurePreserving f R μ :=
    ⟨hm.prodMap hm,(Measure.map_prod_map P P hm hm).symm⟩
  have hμ : IsProbabilityMeasure μ :=
    hpres.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hpres.measurable.aemeasurable).mpr
      inferInstance
  let D : Supply (Ω × Ω) := {
    P := R, prob := inferInstance, f := f, μ := μ, probμ := hμ, pres := hpres
    reg := hline.2.2 α hα Ω P N B hcl
    cut := fun X hx => (hline.2.1 X hx).1
    v := v, speed := zero_le_one.trans (Cell.speed_bounds (Cell.cell_inputs hcl) .output 0).1
    S := S, physical := h, clocks := hclock, gain := hgain, costs := hcost, free := hfree
    uses := (Transfers.conditionalTransfers hc hline α hα Ω P N B hcl).2 }
  exact shared (D := D) (read := read) (k := k)
    ⟨hex,Interior.quiet_line hcl,hlaw,hk,fun q hq => hf Unit (single q) (fun _ => hq)⟩

end TetrominoDeposition.Shells.Common

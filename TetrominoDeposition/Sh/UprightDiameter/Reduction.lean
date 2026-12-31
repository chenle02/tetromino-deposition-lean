/-
Le Chen. IV.3. Uniform constants and assembly, Chapter 20. The stored-law calculation is
adapted from Shells/GainLaw.stored_law to two different spaces.
-/
module

public import TetrominoDeposition.Sh.UprightDiameter.Specialize
public import TetrominoDeposition.Shells.ClockLaw.Closure
public import TetrominoDeposition.Shells.AxisShift.Closure
public import TetrominoDeposition.Cell.Bits
public import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Upright.Priced

open Graphical (Counts Clocks)
open Cell (AxisZ)
open Shells
open Trace.Meet (axis_law edge_clocks axis_support axis_meas)

universe u

/-- A single reference model suffices even for independent random prices.
Only the measure on the two stored halves changes in the statement. -/
private lemma uniform_of_reference {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}
    (hn : Clocks P N) {R : Type} [MeasurableSpace R] {δ : ℝ} {E : R → AxisZ → Prop}
    (h : Diameter.Uniform ((P.prod P).map (sample N)) δ E) : Uniform.{u} δ E := by
  intro Ω' _ P' _ N' hn'
  have hf : Measurable (fun p : Counts × Cell.Bits => Cell.fieldOf p.1 p.2) :=
    Measurable.of_eval fun p => ((Cell.stream_measurable p.2).eval (a := p.1))
  have he : P'.map (Cell.stored N' (fun _ => full)) =
      P.map (Cell.stored N (fun _ => full)) :=
    ((Cell.input_law (edge_clocks hn') (edge_clocks hn)).comp (Cell.store_meas.comp hf)).map_eq
  dsimp only
  rw [he,axis_law hn]
  exact h

theorem diameterFromPanels : DiameterFromPanels.{u} := by
  intro _ S g hs panels
  obtain ⟨Ω, m, P, hp, N, _, hN⟩ := Cell.bits_exist.{u} 1
  have hn := hN.1
  obtain ⟨hb,ho,hg⟩ := panels Ω P N hn
  let D : Core.Basis (Ω × Ω) := {
    law := P.prod P
    prob := inferInstance
    read := sample N
    meas := (axis_meas hn).prodMap (axis_meas hn)
    vel := g
    S := S
    physical := hs
    clocks := clockLawSupply axisShift 1 Ω P N _ (edge_clocks hn)
    gain := hg
    ordinary := ho
    bins := hb
    support := axis_support hn
    cut := fun X _ => CuttingPlanarity.cutting X }
  refine ⟨?_,?_,?_⟩
  · intro p K κ hP hK hκ
    obtain ⟨c,C,hc,hC,ht⟩ := D.small (D.family hK) hP hκ
    refine ⟨c,C,hc,hC,?_⟩
    filter_upwards [ht] with T hT
    intro s a n l hl
    exact ⟨uniform_of_reference hn (hT a n l hl).1,uniform_of_reference hn (hT a n l hl).2⟩
  · intro K hK d hd
    obtain ⟨C,hC,hm⟩ := D.pair_cut (D.family hK) d hd
    refine ⟨C,hC,?_⟩
    filter_upwards [hm] with M hM
    filter_upwards [hM] with T hT
    intro s a c hc hc' n ends he
    exact uniform_of_reference hn (hT a c hc hc' n ends he)
  · intro K hK ρ δ hρ hδ
    filter_upwards [D.pair_layers (D.family hK) ρ δ hρ hδ] with M hM
    filter_upwards [hM] with T hT
    intro a n ends he
    exact uniform_of_reference hn (hT a n ends he)

theorem fromParts : FromParts.{u} := by
  intro ht ha hb hc hd hp S g hs _ hf _ _ hi hA hB hF
  refine hd hp S g hs ?_
  intro Ω _ P _ N hn
  exact ⟨ha ht hp S g hs hf Ω P N hn,hb ht hp S g hs hi Ω P N hn,
    hc ht hp S g hs hA hB hF Ω P N hn⟩

end TetrominoDeposition.Sh.Upright.Priced

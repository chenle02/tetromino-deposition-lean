/-
Le Chen. S6 insertion. Independent draws, joint output law and correctness on original
samples. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.ActualMerge
public import TetrominoDeposition.Shells.Insertion.SplitProof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

universe u

variable {I : Type} {μ : Measure AxisZ} {read : Reader} {k : Request → Rule}
  {r : I → Request} {o : I → Origin} {J : Finset I}

lemma Plan.finite [Fintype I] [IsProbabilityMeasure μ] {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → AxisZ}
    (p : Plan μ read k r) (h : Original P f μ)
    (hs : ∀ o J, Compatible r o J → Separated μ read r o J) :
    FiniteChanges P f μ read k r := by
  have : IsProbabilityMeasure (uniforms I) := by unfold uniforms; infer_instance
  refine ⟨p.sampling,fun o J hc => ⟨p.output (hs o J hc),?_⟩⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.regular,
    Measure.quasiMeasurePreserving_fst.ae (h.faces r o),p.clear h o,
    p.actual_output h (hs o J hc)] with w hx hq ha hy
  exact actual_correct p hc hx hq ha (fun i => (p.rule i).fresh _ _) hy.1 hy.2

lemma original_clocks {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} {B : Ω → Cell.Bits}
    (h : MarkedClocks α P N B) :
    let g := Cell.stored N B
    let Q := P.map g
    Original (P.prod P) (Prod.map g g) (Q.prod Q) := by
  have hm := Cell.stored_meas h
  refine ⟨⟨hm.prodMap hm,(Measure.map_prod_map P P hm hm).symm⟩,?_,Interior.quiet_line h⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Selected.good_half_ae h),
    Measure.quasiMeasurePreserving_snd.ae (Selected.good_half_ae h)] with w hx hy
  exact hx.axis hy

end TetrominoDeposition.Shells.Insertion

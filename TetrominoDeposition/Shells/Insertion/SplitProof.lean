/-
Le Chen. S6 insertion. Joint factorization for a fixed compatible collection. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Insertion.SplitJoint
public import TetrominoDeposition.Shells.Insertion.SplitSamples
public import TetrominoDeposition.Shells.Insertion.SplitResidual

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag RecordZ)
open Graphical (Time)

variable {I : Type}

lemma split_law {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} {B : Ω → Cell.Bits}
    (h : MarkedClocks α P N B) {read : Reader} (he : Extraction read)
    (r : I → Request) (o : I → Origin) (J : Finset I) (hb : ∀ i, 0 < (r i).band.span)
    (hc : Compatible r o J) :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    MeasurePreserving (fun X => (residual read r o J X,
      fun i : ↥J => read (r i).band (o i) X)) μ
      ((μ.map (residual read r o J)).prod
        (Measure.pi fun i : ↥J => μ.map (read (r i).band (o i)))) := by
  let Q := P.map (Cell.stored N B)
  have hm : MeasurePreserving (Cell.stored N B) P Q := ⟨Cell.stored_meas h,rfl⟩
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
    hm.measurable.aemeasurable).mpr inferInstance
  let C : ↥J → AxisZ → Code := fun i => read (r i).band (o i)
  have hf := hm.prod hm
  refine Split.joint (C := C) hf (residual_meas he r o J hb)
    (fun i => Split.read_meas he (hb i) (o i)) ?_
  intro i
  refine ⟨_,(Split.swapped_law h (r i).band (o i)).comp (hf.prod hf),?_⟩
  filter_upwards [Split.swapped_ae h (hb i) (o i)] with w hw
  obtain ⟨hx,hy,hz,hw⟩ := hw
  exact ⟨hw.rest he hb hc i.property hx hz,
    Split.read_eq he (hb i) hz hy (fun t z => (hw t z).1),
    fun j hj => hw.other he hb hc i.property j.property
      (fun h => hj (Subtype.ext h)) hx hz⟩

end TetrominoDeposition.Shells.Insertion

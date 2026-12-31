/-
Le Chen. S6 insertion. Conditional insertion for a finite family of translated marked boxes.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.ActualProof
public import TetrominoDeposition.Shells.Insertion.ReadProof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

universe u

/-- The reference rules are fixed before the translations and the subcollection. -/
theorem translatedInsertion : TranslatedInsertion.{u} := by
  refine ⟨reader,reader_extract,?_⟩
  intro α _ Ω _ P _ N B h g f Q μ
  have horig : Original (P.prod P) f μ := original_clocks h
  have : IsProbabilityMeasure μ :=
    horig.pres.map_eq ▸ (Measure.isProbabilityMeasure_map_iff
      horig.pres.measurable.aemeasurable).mpr inferInstance
  obtain ⟨k,hk⟩ := realize_all h reader_extract
  refine ⟨reader_law h,k,fun r hr => (hk r hr).local_change,?_⟩
  intro I _ r ha
  have p : Plan μ reader k r :=
    ⟨reader_extract,ha,fun i => reader_law h _ (ha i).1,
      fun i => local_proper h reader_extract (ha i).1,fun i => hk _ (ha i)⟩
  exact p.finite horig fun o J hc =>
    split_law h reader_extract r o J (fun i => (ha i).1) hc

end TetrominoDeposition.Shells.Insertion

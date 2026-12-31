/-
Le Chen. S6 insertion. A countable full measure event prevents collisions. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.ActualCode
public import TetrominoDeposition.Shells.Insertion.MeshProof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {I : Type} {μ : Measure AxisZ} {read : Reader} {k : Request → Rule}
  {r : I → Request} {o : I → Origin} {J : Finset I}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → AxisZ}

lemma Original.simple (h : Original P f μ) : ∀ᵐ X ∂μ, SimpleCounts X := by
  rw [← h.pres.map_eq]
  exact (ae_map_iff h.pres.measurable.aemeasurable simple_meas).mpr
    (h.regular.mono fun _ hx => simple_regular hx)

lemma Plan.actual_output [Fintype I] [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (p : Plan μ read k r) (h : Original P f μ) (hs : Separated μ read r o J) :
    ∀ᵐ w ∂P.prod (uniforms I),
      let Y := changed read k r o J (f w.1,w.2)
      SimpleCounts Y ∧ Y ∈ jointEvent read r o J := by
  have : IsProbabilityMeasure (uniforms I) := by unfold uniforms; infer_instance
  have hm : MeasurePreserving (changed read k r o J) (μ.prod (uniforms I))
      (ProbabilityTheory.cond μ (jointEvent read r o J)) :=
    ⟨p.out_meas o J,p.output_map hs⟩
  have he : ∀ᵐ X ∂ProbabilityTheory.cond μ (jointEvent read r o J), SimpleCounts X :=
    cond_absolutelyContinuous.ae_le h.simple
  exact (hm.comp (h.pres.prod (MeasurePreserving.id (uniforms I)))).quasiMeasurePreserving.ae
    (he.and (ae_cond_mem (p.joint_meas o J)))

def Clear (r : I → Request) (o : I → Origin) (d : I → Code) :=
  ∀ i, Avoids (o i) 0 (d i) ∧ ∀ j, Avoids (o i) (o j).1 (d i) ∧
    Avoids (o i) ((o j).1 + (r j).band.span) (d i)

lemma Plan.clear [Fintype I] [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (p : Plan μ read k r) (h : Original P f μ) (o : I → Origin) :
    ∀ᵐ w ∂P.prod (uniforms I), Clear r o (draw read k r o (f w.1) w.2) :=
  ae_all_iff.mpr fun i => (p.actual_avoids h i o 0).and
    (ae_all_iff.mpr fun j => (p.actual_avoids h i o (o j).1).and
      (p.actual_avoids h i o ((o j).1 + (r j).band.span)))

lemma Original.faces [Fintype I] (h : Original P f μ) (r : I → Request) (o : I → Origin) :
    ∀ᵐ w ∂P, Quiet r o (f w) := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [h.quiet (o i).1,h.quiet ((o i).1 + (r i).band.span)] with w hl hr z
  exact ⟨hl z,hr z⟩

end TetrominoDeposition.Shells.Insertion

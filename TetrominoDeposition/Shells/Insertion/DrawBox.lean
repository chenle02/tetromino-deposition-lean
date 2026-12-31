/-
Le Chen. S6 insertion. Condition only the selected coordinates. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.DrawRestore
public import TetrominoDeposition.Shells.Insertion.BoxProof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {I : Type} {μ : Measure AxisZ} {read : Reader} {k : Request → Rule}
  {r : I → Request} {o : I → Origin} {J : Finset I}

abbrev Separated (μ : Measure AxisZ) (read : Reader) (r : I → Request)
    (o : I → Origin) (J : Finset I) :=
  MeasurePreserving (contents read r o J) μ
    ((μ.map (residual read r o J)).prod
      (Measure.pi fun i : ↥J => μ.map (read (r i).band (o i))))

lemma joint_iff (read : Reader) (r : I → Request) (o : I → Origin) (J : Finset I) :
    jointEvent read r o J =
      {X | ∀ i : ↥J, read (r i).band (o i) X ∈ (r i).event} := by
  ext X
  simp [jointEvent,SuccessAt]

namespace Plan

variable (p : Plan μ read k r)
include p

lemma joint_meas (o : I → Origin) (J : Finset I) :
    MeasurableSet (jointEvent read r o J) := by
  rw [joint_iff]
  exact Graphical.test_forall fun i => (p.adm i).2.1.preimage (p.read_at i _).measurable

lemma revised_meas (o : I → Origin) (J : Finset I) : Measurable (revised read k r o J) := by
  refine Measurable.prodMk ((residual_meas p.extract r o J
    (fun i => (p.adm i).1)).comp measurable_fst) (Measurable.of_eval fun i => ?_)
  exact (p.rule i).joined_meas.comp
    (((p.read_at i _).measurable.comp measurable_fst).prodMk measurable_snd.eval)

lemma revised_law [IsProbabilityMeasure μ] (hs : Separated μ read r o J) :
    μ (jointEvent read r o J) = ∏ i ∈ J, mass μ read (r i) ∧
    (μ.prod (uniforms ↥J)).map (revised read k r o J) =
      (ProbabilityTheory.cond μ (jointEvent read r o J)).map (contents read r o J) := by
  let ν := fun i : ↥J => localLaw μ read (r i).band
  let c := fun X (i : ↥J) => read (r i).band (o i) X
  let a := residual read r o J
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => local_prob p.extract (p.adm i).1
  have h : MeasurePreserving (fun X => (a X,c X)) μ
      ((μ.map a).prod (Measure.pi ν)) := by
    unfold Separated at hs
    have he : (fun i : ↥J => μ.map (read (r i).band (o i))) = ν := funext fun i => p.shift i _
    rw [he] at hs
    exact hs
  have hb := box_law h (fun i => (r i).event) (fun i => (p.adm i).2.1)
    (fun i => (p.adm i).2.2.2) (fun i => joined (r i).band (k (r i)))
    (fun i => ⟨(p.rule i).joined_meas,(p.rule i).result⟩)
  rw [joint_iff,← Finset.prod_coe_sort J (fun i => mass μ read (r i))]
  exact hb

end Plan

end TetrominoDeposition.Shells.Insertion

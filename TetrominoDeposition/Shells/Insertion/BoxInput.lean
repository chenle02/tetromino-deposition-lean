/-
Le Chen. S6 insertion. Pull a rectangle back to the original sample space. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.BoxCondition

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ)

namespace Box

variable {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {σ : Measure AxisZ} [IsProbabilityMeasure σ] {a : Ω → AxisZ} {c : Ω → I → Code}
  {ν : I → Measure Code} [∀ i, IsProbabilityMeasure (ν i)]

lemma input (hs : MeasurePreserving (fun w => (a w,c w)) P (σ.prod (Measure.pi ν)))
    (E : I → Set Code) (hm : ∀ i, MeasurableSet (E i)) (hp : ∀ i, 0 < ν i (E i)) :
    let A := {w | ∀ i, c w i ∈ E i}
    P A = ∏ i, ν i (E i) ∧
      (ProbabilityTheory.cond P A).map (fun w => (a w,c w)) =
        σ.prod (Measure.pi fun i => ProbabilityTheory.cond (ν i) (E i)) := by
  let T := (univ : Set AxisZ) ×ˢ univ.pi E
  let f := fun w => (a w,c w)
  have ht : MeasurableSet T := MeasurableSet.univ.prod (MeasurableSet.univ_pi hm)
  have he : {w | ∀ i, c w i ∈ E i} = f ⁻¹' T := by
    ext w
    simp [T,f,Set.mem_pi]
  have hmass := hs.measure_preimage ht.nullMeasurableSet
  dsimp only
  rw [he]
  constructor
  · rw [hmass,show T = (univ : Set AxisZ) ×ˢ univ.pi E from rfl,
      Measure.prod_prod,measure_univ,one_mul,Measure.pi_pi]
  · rw [← condition_pi E hm hp,← condition_prod (σ := σ) (ρ := Measure.pi ν)
      (MeasurableSet.univ_pi hm)]
    change (ProbabilityTheory.cond P (f ⁻¹' T)).map f =
      ProbabilityTheory.cond (σ.prod (Measure.pi ν)) T
    ext U hu
    rw [Measure.map_apply hs.measurable hu,ProbabilityTheory.cond_apply (hs.measurable ht),
      ← preimage_inter,hmass,hs.measure_preimage (ht.inter hu).nullMeasurableSet,
      ProbabilityTheory.cond_apply ht]

end Box

end TetrominoDeposition.Shells.Insertion

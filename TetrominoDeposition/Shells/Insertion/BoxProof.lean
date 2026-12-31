/-
Le Chen. S6 insertion. Update independent marked coordinates by independent seeds. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.BoxInput

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ)

namespace Box

variable {I : Type} [Fintype I] {ν : I → Measure Code} [∀ i, IsProbabilityMeasure (ν i)]

lemma seeds (ρ : I → Measure Code) [∀ i, IsProbabilityMeasure (ρ i)]
    (g : I → Code × unitInterval → Code)
    (hg : ∀ i, MeasurePreserving (g i) ((ν i).prod volume) (ρ i)) :
    MeasurePreserving (fun w : (I → Code) × Seeds I => fun i => g i (w.1 i,w.2 i))
      ((Measure.pi ν).prod (uniforms I)) (Measure.pi ρ) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Code unitInterval I
  have he := MeasurePreserving.symm e (measurePreserving_arrowProdEquivProdArrow
    Code unitInterval I ν (fun _ => volume))
  exact (measurePreserving_pi (fun i => (ν i).prod (volume : Measure unitInterval))
    ρ hg).comp he

end Box

lemma box_law {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : Measure AxisZ} [IsProbabilityMeasure σ]
    {a : Ω → AxisZ} {c : Ω → I → Code} {ν : I → Measure Code}
    [∀ i, IsProbabilityMeasure (ν i)]
    (hs : MeasurePreserving (fun w => (a w,c w)) P (σ.prod (Measure.pi ν)))
    (E : I → Set Code) (hm : ∀ i, MeasurableSet (E i)) (hp : ∀ i, 0 < ν i (E i))
    (g : I → Code × unitInterval → Code)
    (hg : ∀ i, MeasurePreserving (g i) ((ν i).prod volume)
      (ProbabilityTheory.cond (ν i) (E i))) :
    let A := {w | ∀ i, c w i ∈ E i}
    P A = ∏ i, ν i (E i) ∧
      (P.prod (uniforms I)).map (fun w => (a w.1,fun i => g i (c w.1 i,w.2 i))) =
        (ProbabilityTheory.cond P A).map (fun w => (a w,c w)) := by
  obtain ⟨ha,he⟩ := Box.input hs E hm hp
  let ρ := fun i => ProbabilityTheory.cond (ν i) (E i)
  have : ∀ i, IsProbabilityMeasure (ρ i) :=
    fun i => ProbabilityTheory.cond_isProbabilityMeasure (hp i).ne'
  have : IsProbabilityMeasure (uniforms I) := by unfold uniforms; infer_instance
  have ht := hs.prod (MeasurePreserving.id (uniforms I))
  have hu := (measurePreserving_prodAssoc σ (Measure.pi ν) (uniforms I)).comp ht
  have hv := ((MeasurePreserving.id σ).prod (Box.seeds ρ g hg)).comp hu
  exact ⟨ha,hv.map_eq.trans he.symm⟩

end TetrominoDeposition.Shells.Insertion

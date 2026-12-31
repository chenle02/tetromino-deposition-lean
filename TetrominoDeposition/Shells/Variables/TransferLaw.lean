/-
Le Chen. Transfer the clock law only after checking the paths on the original space. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Decode

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (Bits RecordZ stored)
open Graphical (Counts Time regular)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {N : Ω → Counts} {N' : Ω' → Counts} {B : Ω → Bits} {α : unitInterval}

lemma rate_transfer (h : RateOne P N)
    (h' : MeasurePreserving N' P' (P.map N))
    (hp : ∀ᵐ w ∂P', ∀ i, N' w i 0 = 0 ∧ Monotone (N' w i) ∧ IsCadlag (N' w i)) :
    RateOne P' N' := by
  have hq : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff h.1.aemeasurable).mpr inferInstance
  have hn : MeasurePreserving N P (P.map N) := ⟨h.1,rfl⟩
  have hx {ι E : Type} [MeasurableSpace E] {f : ι → Counts → E}
      (mf : ∀ i, Measurable (f i)) (hi : iIndepFun (fun i => f i ∘ N) P) :
      iIndepFun (fun i => f i ∘ N') P' :=
    (indep_pull h' mf).mpr ((indep_pull hn mf).mp hi)
  refine ⟨h'.measurable,hp,?_,?_,?_⟩
  · exact hx (f := fun i n => n i) (fun i => measurable_pi_apply i) h.2.2.1
  · intro i k t ht
    exact hx (f := fun (j : Fin k) n => n i (t j.succ) - n i (t j.castSucc))
      (fun _ => by fun_prop) (h.2.2.2.1 i k t ht)
  · intro i s t hst
    let g := fun n : Counts => n i t - n i s
    have mg : Measurable g := by unfold g; fun_prop
    refine ⟨(mg.comp h'.measurable).aemeasurable,?_⟩
    have e : P'.map (g ∘ N') = P.map (g ∘ N) := by
      rw [← Measure.map_map mg h'.measurable, h'.map_eq, Measure.map_map mg h.1]
    exact e.trans (h.2.2.2.2 i s t hst).map_eq

lemma total_rate (h : MarkedClocks α P N B)
    {f : Ω' → RecordZ} (hf : MeasurePreserving f P' (P.map (stored N B)))
    (ht : ∀ᵐ w ∂P', Trace (f w)) : RateOne P' (total ∘ f) := by
  apply rate_transfer h.1 _ (ht.mono fun _ hh => total_path hh)
  refine ⟨total_meas.comp hf.measurable,?_⟩
  change P'.map (total ∘ f) = _
  rw [← Measure.map_map total_meas hf.measurable, hf.map_eq,
    Measure.map_map total_meas (Cell.stored_meas h)]
  exact congrArg (Measure.map · P) (funext fun ω => total_store (N ω) (B ω))

def HalfSupport (x : RecordZ) : Prop :=
  Trace x ∧ regular (total x) ∧
    ∀ k i, ¬ Graphical.ring (total x) i (radius k).toNNReal

lemma half_support (h : MarkedClocks α P N B)
    {f : Ω' → RecordZ} (hf : MeasurePreserving f P' (P.map (stored N B)))
    (ht : ∀ᵐ w ∂P', Trace (f w)) : ∀ᵐ w ∂P', HalfSupport (f w) := by
  have hr := total_rate h hf ht
  have hq : ∀ᵐ w ∂P', ∀ k i, ¬ Graphical.ring (total (f w)) i (radius k).toNNReal :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => Cell.quiet_at hr i _
  filter_upwards [ht, Graphical.regular_ae hr, hq] with w h1 h2 h3
  exact ⟨h1,h2,h3⟩

end TetrominoDeposition.Shells.Variables

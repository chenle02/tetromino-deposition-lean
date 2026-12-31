/-
Le Chen. Marked descendants on the line. Book, Chapters 13 and 14.
-/
module

public import TetrominoDeposition.Cell.DescendantTarget
public import TetrominoDeposition.Graphical.Inputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {B R : Ω → Bits} {α β : unitInterval} {r t : Time}
  {p : ParentHistory} {y : ℤ}

lemma pull_marked (h : MarkedClocks α P N B) {q : S → Ω} (hq : MeasurePreserving q Q P) :
    MarkedClocks α Q (N ∘ q) (B ∘ q) := by
  obtain ⟨⟨mn,hp,hi,hj,hl⟩,mb,hb,hu,hv⟩ := h
  refine ⟨⟨mn.comp hq.measurable,hq.quasiMeasurePreserving.ae hp,
    pull_indep hq (fun _ => mn.eval) hi,?_,?_⟩,mb.comp hq.measurable,?_,
    pull_indep hq (fun _ => mb.eval) hu,fun i => (hv i).comp hq.hasLaw⟩
  · intro i k d hd
    exact pull_indep hq (fun _ => mn.eval.eval.sub mn.eval.eval) (hj i k d hd)
  · exact fun i s t hst => (hl i s t hst).comp hq.hasLaw
  · apply (indepFun_iff_map_prod_eq_prod_map_map (mn.comp hq.measurable).aemeasurable
      (mb.comp hq.measurable).aemeasurable).mpr
    change Q.map ((fun ω => (N ω,B ω)) ∘ q) = _
    rw [← Measure.map_map (mn.prodMk mb) hq.measurable,← Measure.map_map mn hq.measurable,
      ← Measure.map_map mb hq.measurable,hq.map_eq]
    exact hb.map_prod_eq_prod_map_map mn.aemeasurable mb.aemeasurable

lemma add_priorities (h : MarkedClocks α P N B) (β : unitInterval) :
    ∃ μ : Measure Bits, IsProbabilityMeasure μ ∧
      MarkedClocks α (P.prod μ) (N ∘ Prod.fst) (B ∘ Prod.fst) ∧
      Priorities β (P.prod μ) (N ∘ Prod.fst) (B ∘ Prod.fst) Prod.snd := by
  let ν := bernoulliMeasure true false β
  let μ : Measure Bits := Measure.infinitePi fun _ => ν
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hs : MeasurePreserving Prod.snd (P.prod μ) μ := measurePreserving_snd
  refine ⟨μ,this,pull_marked h measurePreserving_fst,measurable_snd,
    indepFun_prod (h.1.1.prodMk h.2.1) measurable_id,?_,?_⟩
  · exact pull_indep hs (fun i => measurable_pi_apply i)
      (iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id))
  · exact fun i => ((eval_preserving ν i).comp hs).hasLaw

end TetrominoDeposition.Cell

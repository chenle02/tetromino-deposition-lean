/-
Le Chen. T:line-variance (c), proof: the joint law of the kept history, the rejected one
and the extra bits. Book, Chapter 13 (S:jar-more, L:jar-law, Step 3).
-/
module

public import TetrominoDeposition.EveryJar.CandidateMarks

@[expose] public section
noncomputable section

set_option autoImplicit false

universe v

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.EveryJar

open Graphical Cell Cell.Retention

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

/-- An independent fair mask makes the clocks marked clocks. -/
lemma jarMaskClocks (h : Clocks P N) :
    MarkedClocks unitInterval.half (P.prod (coinLaw unitInterval.half))
      (N ∘ Prod.fst) Prod.snd := by
  let Q := coinLaw unitInterval.half
  have hq : MeasurePreserving Prod.fst (P.prod Q) P := measurePreserving_fst
  have hs : MeasurePreserving Prod.snd (P.prod Q) Q := measurePreserving_snd
  obtain ⟨mn, hp, hi, hj, hl⟩ := h
  refine ⟨⟨mn.comp hq.measurable, hq.quasiMeasurePreserving.ae hp,
    pull_indep hq (fun _ => mn.eval) hi, ?_, ?_⟩, measurable_snd,
    indepFun_prod mn measurable_id,
    pull_indep hs (fun i => measurable_pi_apply i) (coin_iid unitInterval.half),
    fun i => ((coin_eval _ i).comp hs).hasLaw⟩
  · intro i k d hd
    exact pull_indep hq (fun _ => mn.eval.eval.sub mn.eval.eval) (hj i k d hd)
  · exact fun i s t hst => (hl i s t hst).comp hq.hasLaw

lemma jarCounts_law (h : Clocks P N) :
    MeasurePreserving pairCounts ((P.map N).prod (coinLaw unitInterval.half))
      ((P.map N).prod (P.map N)) := by
  have he := pairCounts_law (jarMaskClocks h)
  have hm : (P.prod (coinLaw unitInterval.half)).map (N ∘ Prod.fst) = P.map N := by
    rw [← Measure.map_map h.1 measurable_fst, measurePreserving_fst.map_eq]
  rwa [hm] at he

/-- The clocks and the marks have a product law. -/
lemma jarInput_law [IsProbabilityMeasure μ] (h : Inputs μ P N B) :
    P.map (fun ω => (N ω, B ω)) = (P.map N).prod (jarMarks μ) := by
  obtain ⟨hc, mb, hi, hu, hl⟩ := h
  rw [hi.map_prod_eq_prod_map_map hc.1.aemeasurable mb.aemeasurable]
  have e := hu.map_fun_eq_infinitePi_map (fun _ => mb.eval)
  have he : (fun j => P.map (fun ω => B ω j)) = fun _ : ℤ × ℕ => μ :=
    funext fun j => (hl j).map_eq
  rw [he] at e
  exact congrArg _ e

/-- The marks and the extra bits at a fixed mask. -/
def jarAtMask (K : Bits) (x : Marks × Bits) : (Marks × Marks) × Bits :=
  ((jarCompress K true x.1, jarCompress K false x.1), compress K false x.2)

lemma jarAtMask_meas :
    Measurable fun p : (Counts × Bits) × Marks × Bits => jarAtMask p.1.2 p.2 := by
  have hm (e : Bool) : Measurable fun p : (Counts × Bits) × Marks × Bits =>
      jarCompress p.1.2 e p.2.1 :=
    (jarCompress_meas e).comp (measurable_fst.snd.prodMk measurable_snd.fst)
  exact ((hm true).prodMk (hm false)).prodMk
    ((compress_meas false).comp (measurable_fst.snd.prodMk measurable_snd.snd))

lemma jarSkew_law [IsProbabilityMeasure μ] (h : Clocks P N) (δ : unitInterval) :
    MeasurePreserving
      (fun p : (Counts × Bits) × Marks × Bits => (pairCounts p.1, jarAtMask p.1.2 p.2))
      (((P.map N).prod (coinLaw unitInterval.half)).prod ((jarMarks μ).prod (coinLaw δ)))
      (((P.map N).prod (P.map N)).prod
        (((jarMarks μ).prod (jarMarks μ)).prod (coinLaw δ))) := by
  have : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff h.1.aemeasurable).mpr inferInstance
  apply (jarCounts_law h).skew_product (g := fun p x => jarAtMask p.2 x) jarAtMask_meas
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae rich_mask_ae] with p hp
  exact ((jarCompress_pair hp μ).prod (compress_law hp false δ)).map_eq

theorem jarProposalLaw : JarProposalLaw.{v} := by
  intro μ _ δ Ω _ P _ N B h X ρ
  have : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff h.1.1.aemeasurable).mpr inferInstance
  have hX : MeasurePreserving X P ((P.map N).prod (jarMarks μ)) :=
    ⟨h.1.1.prodMk h.2.1, jarInput_law h⟩
  rw [show ρ = (P.map N).prod (jarMarks μ) from jarInput_law h]
  have h₁ := (pair_by_side (P.map N) (jarMarks μ) (coinLaw unitInterval.half) (coinLaw δ)).comp
    (hX.prod (trial_pair_law δ))
  have h₂ := ((pair_by_side (P.map N) (P.map N) (jarMarks μ) (jarMarks μ)).prod
    (MeasurePreserving.id (coinLaw δ))).comp
      (left_assoc ((P.map N).prod (P.map N)) ((jarMarks μ).prod (jarMarks μ)) (coinLaw δ))
  exact h₂.comp ((jarSkew_law h.1 δ).comp h₁)

end TetrominoDeposition.EveryJar

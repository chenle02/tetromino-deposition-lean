/-
Le Chen. Independent jar rows for the common and private clocks. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SplitTarget
public import TetrominoDeposition.Cell.Bits
public import TetrominoDeposition.Graphical.Inputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter

namespace TetrominoDeposition.Ring

open Graphical

private lemma pull_marked {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
    {p : Ω → S} {θ : unitInterval} {N : S → Counts} {B : S → Cell.Bits}
    (hp : MeasurePreserving p P Q) (h : MarkedClocks θ Q N B) :
    MarkedClocks θ P (N ∘ p) (B ∘ p) := by
  obtain ⟨⟨mn,paths,sites,steps,laws⟩,mb,hi,hb,lb⟩ := h
  have ln := hasLaw_map (mn.aemeasurable (μ := Q))
  have lm := hasLaw_map (mb.aemeasurable (μ := Q))
  have hin : IndepFun (N ∘ p) (B ∘ p) P :=
    (indepFun_iff_hasLaw_prodMk_prod (ln.comp hp.hasLaw) (lm.comp hp.hasLaw)).mpr
      ((hi.hasLaw_prod ln lm).comp hp.hasLaw)
  refine ⟨⟨mn.comp hp.measurable, hp.quasiMeasurePreserving.ae paths,
    pull_indep hp (fun _ => mn.eval) sites, ?_,
    fun i s t hst => (laws i s t hst).comp hp.hasLaw⟩,
    mb.comp hp.measurable, hin, pull_indep hp (fun _ => mb.eval) hb,
    fun i => (lb i).comp hp.hasLaw⟩
  intro i m t ht
  exact pull_indep hp (fun _ => mn.eval.eval.sub mn.eval.eval) (steps i m t ht)

/-- Adjoin a fresh product of marks to the entire marked clock record. -/
lemma split_inputs_exist.{u} (M : ℕ) (θ : unitInterval)
    (μ : Measure Mark) [IsProbabilityMeasure μ] :
    ∃ (S : Type u) (_ : MeasurableSpace S) (P : Measure S), IsProbabilityMeasure P ∧
      ∃ (N : S → Counts) (B : S → Cell.Bits) (U : S → JarRows M),
        SplitInputs θ μ P N B U := by
  obtain ⟨S,m,P,hP,N,B,h⟩ := Cell.bits_exist.{u} θ
  let R : Measure (JarRows M) := Measure.infinitePi fun _ => μ
  have : IsProbabilityMeasure R := by unfold R; infer_instance
  have hp : MeasurePreserving Prod.fst (P.prod R) P := measurePreserving_fst
  have hr : MeasurePreserving Prod.snd (P.prod R) R := measurePreserving_snd
  refine ⟨S × JarRows M, inferInstance, P.prod R, inferInstance, N ∘ Prod.fst, B ∘ Prod.fst,
    Prod.snd, pull_marked hp h, measurable_snd, ?_,
    fun i => ((eval_preserving μ i).comp hr).hasLaw,
    indepFun_prod (h.1.1.prodMk h.2.1) measurable_id⟩
  exact pull_indep hr (fun i => measurable_pi_apply i)
    (iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id))

end TetrominoDeposition.Ring

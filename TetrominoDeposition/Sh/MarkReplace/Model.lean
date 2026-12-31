/-
Le Chen. P:sh-chord A3, Chapter 20. Lift any graphical input to complete records, retaining
the entire input law. The law on this subtype is unique by LineVariance.inputs_law and
tape_inj. Adapted from Cell/FilmLift, FilmTransfer and FilmModel.
-/
module

public import TetrominoDeposition.Sh.MarkReplace.Cuts
public import TetrominoDeposition.Cell.FilmTransfer
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.LineVariance.LineModelProof

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : Cell.Chord.TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y o κ : ℝ}

def emptyFilm : Film :=
  ⟨(fun _ _ => 0,fun _ => (19,false)),
    fun _ => ⟨rfl,monotone_const,continuous_const.isCadlag⟩⟩

omit [IsProbabilityMeasure P] in
lemma film_lift (hc : Inputs μ P N M) :
    ∃ f : Ω → Film, Measurable f ∧
      ∀ᵐ ω ∂P, tape (f ω) = (N ω,M ω) := by
  classical
  let X := recordOf N M
  have hm : Measurable X := record_meas hc
  have he : ∀ᵐ ω ∂P, X ω ∈ filmSpace :=
    hc.1.2.1
  obtain ⟨D,hD,hd,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  let Y : Ω → Catalogue := fun ω => if ω ∈ D then tape emptyFilm else X ω
  have hY : Measurable Y := Measurable.ite hd measurable_const hm
  have hv (ω) : Y ω ∈ filmSpace := by
    unfold Y
    split
    · exact emptyFilm.property
    next h => exact Classical.byContradiction fun k => h (hD k)
  refine ⟨fun ω => ⟨Y ω,hv ω⟩,hY.subtype_mk,?_⟩
  have hn : ∀ᵐ ω ∂P, ω ∉ D := ae_iff.mpr (by simpa using hz)
  exact hn.mono fun _ hw => ite_eq_right hw

omit [IsProbabilityMeasure P] in
lemma film_law {f : Ω → Film} (hc : Inputs μ P N M) (hm : Measurable f)
    (hf : ∀ᵐ ω ∂P, tape (f ω) = (N ω,M ω)) :
    IdentDistrib (fun ω => (N ω,M ω)) (fun g => (frames g,labels g)) P (P.map f) := by
  have h := frames_meas.prodMk labels_meas
  refine ⟨(hc.1.1.prodMk hc.2.1).aemeasurable,h.aemeasurable,?_⟩
  rw [Measure.map_map h hm]
  apply Measure.map_congr
  filter_upwards [hf] with ω hω
  exact hω.symm

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

lemma film_marked (hc : Inputs μ P N M)
    (he : IdentDistrib (fun ω => (N ω,M ω)) (fun f => (frames f,labels f)) P ρ) :
    Inputs μ ρ frames labels := by
  have hN : IdentDistrib N frames P ρ := he.comp measurable_fst
  have hM : IdentDistrib M labels P ρ := he.comp measurable_snd
  obtain ⟨⟨mn,_,hi,hj,hl⟩,mb,hb,hu,hv⟩ := hc
  refine ⟨⟨frames_meas,Eventually.of_forall (fun f => f.property),
    Cell.Chord.carry_independence mn frames_meas hN (fun i f => f i) (fun _ => measurable_pi_apply _) hi,
    ?_,?_⟩,labels_meas,?_,Cell.Chord.carry_independence mb labels_meas hM (fun i f => f i)
      (fun _ => measurable_pi_apply _) hu,fun i => (hM.comp (measurable_pi_apply i)).hasLaw (hv i)⟩
  · intro i n t ht
    exact Cell.Chord.carry_independence mn frames_meas hN
      (fun j : Fin n => fun f => f i (t j.succ) - f i (t j.castSucc))
      (fun _ => by fun_prop) (hj i n t ht)
  · intro i s t hst
    have h : Measurable (fun f : Counts => f i t - f i s) :=
      by fun_prop
    exact (hN.comp h).hasLaw (hl i s t hst)
  apply (indepFun_iff_map_prod_eq_prod_map_map frames_meas.aemeasurable labels_meas.aemeasurable).mpr
  rw [← he.map_eq,← hN.map_eq,← hM.map_eq]
  exact hb.map_prod_eq_prod_map_map mn.aemeasurable mb.aemeasurable

lemma build_model (hc : Inputs μ P N M) :
    ∃ (ρ : Measure Film) (_ : IsProbabilityMeasure ρ), Inputs μ ρ frames labels ∧
      ∃ f : Ω → Film, MeasurePreserving f P ρ ∧ ∀ᵐ ω ∂P, tape (f ω) = (N ω,M ω) := by
  obtain ⟨f,hm,hf⟩ := film_lift hc
  have hp : MeasurePreserving f P (P.map f) := ⟨hm,rfl⟩
  have hρ : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  exact ⟨P.map f,hρ,film_marked hc (film_law hc hm hf),f,hp,hf⟩

lemma onto_model (hc : Inputs μ P N M) (hρ : Inputs μ ρ frames labels) :
    ∃ f : Ω → Film, MeasurePreserving f P ρ ∧ ∀ᵐ ω ∂P, tape (f ω) = (N ω,M ω) := by
  obtain ⟨f,hm,hf⟩ := film_lift hc
  refine ⟨f,⟨hm,tape_inj ?_⟩,hf⟩
  rw [Measure.map_map tape_meas hm,Measure.map_congr (show tape ∘ f =ᵐ[P]
    recordOf N M from hf),← record_tape]
  exact (LineVariance.inputs_law hc hρ).map_eq

lemma gain_equiv (hc : Inputs μ P N M) (hρ : Inputs μ ρ frames labels)
    (t : Time) (w : ℝ) (z : ℤ) :
    IdentDistrib (scoreFromZero N M .output w z t)
      (scoreFromZero frames labels .output w z t) P ρ := by
  have hr := (LineVariance.inputs_law hc hρ).comp scores_meas
  have h := hr.comp (show Measurable (fun a : ScoreField => (a z (initialWindow t) .output w).1)
    from measurable_id.eval.eval.eval.eval.fst)
  refine IdentDistrib.trans (IdentDistrib.of_ae_eq h.aemeasurable_fst ?_).symm
    (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd ?_))
  · exact (search_event hc.1).mono fun ω hw =>
      congrArg (fun a : ScoreField => (a z (initialWindow t) .output w).1)
        (scores_eq hw.1 hw.2 (M ω))
  exact (search_event hρ.1).mono fun ω hw =>
    congrArg (fun a : ScoreField => (a z (initialWindow t) .output w).1)
      (scores_eq hw.1 hw.2 (labels ω))

end TetrominoDeposition.Sh.Link.MarkReplace

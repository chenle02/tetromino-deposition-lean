/-
Le Chen. The common model and law of the anchor field. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Scales.PartsTarget
public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Graphical.Inputs

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Scales

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma clock_example :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ N : Ω → Counts, Clocks P N := by
  obtain ⟨Ω,ms,P,hp,N,_,h⟩ := inputs_exist.{u} (Measure.dirac ((10,false) : Mark))
  exact ⟨Ω,ms,P,hp,N,h.1⟩

lemma field_law (q : AnchorLayer.{u}) (hn : Clocks P N)
    {S : Type u} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {M : S → Counts} (hm : Clocks Q M) :
    IdentDistrib (fun ω => anchorField 1 (N ω)) (fun ω => anchorField 1 (M ω)) P Q := by
  have hd : IdentDistrib N M P Q := independent_family hn.2.2.1 hm.2.2.1
    (fun _ => hn.1.eval) (fun _ => hm.1.eval) fun i => site_law hn hm i i
  obtain ⟨f,hf,he⟩ := q.1.1 1 ⟨one_pos,le_rfl⟩
  let F : Counts → AnchorField := fun n i w => f (w,n) i
  have hF : Measurable F := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun w => ?_
    exact (measurable_pi_apply i).comp (hf.comp (measurable_const.prodMk measurable_id))
  have h := hd.comp hF
  refine (IdentDistrib.of_ae_eq h.aemeasurable_fst ?_).symm.trans
    (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd ?_))
  · filter_upwards [q.1.2 Ω P N hn] with ω h
    exact funext fun i => funext fun w => he _ h.1 h.2 w i
  · filter_upwards [q.1.2 S Q M hm] with ω h
    exact funext fun i => funext fun w => he _ h.1 h.2 w i

lemma read_output (i : ℤ) (w : Window) (a : ℝ) :
    Measurable (fun X : AnchorField => (X i w).2 .output a) :=
  (measurable_pi_apply a).comp ((measurable_pi_apply EndFixed.output).comp
    (measurable_snd.comp ((measurable_pi_apply w).comp (measurable_pi_apply i))))

lemma score_law (q : AnchorLayer.{u}) (hn : Clocks P N) (t : Time) (a : ℝ) (i : ℤ) :
    IdentDistrib (anchorScore N t a i) (anchorScore N t a 0) P P := by
  have hd := (q.2.2.2.2.1 1 ⟨one_pos,le_rfl⟩ Ω P N hn).1 i
  unfold anchorScore
  simpa only [Function.comp_def,shift,zero_add,anchorField] using
    hd.comp (read_output 0 (initialWindow t) a)

lemma flat_two (q : AnchorLayer.{u}) (hn : Clocks P N) (t : Time) :
    MemLp (anchorScore N t 0 0) 2 P := by
  obtain ⟨_,_,m⟩ := q.2.2.2.1.1 2 (span (initialWindow t))
  unfold anchorScore
  simpa using
    ((m 1 ⟨one_pos,le_rfl⟩ Ω P N hn (initialWindow t) le_rfl).1 0 .output 0).1

lemma mad_eq (q : AnchorLayer.{u}) (hn : Clocks P N)
    {S : Type u} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {M : S → Counts} (hm : Clocks Q M) (t : Time) :
    anchorMad P N t 0 = anchorMad Q M t 0 := by
  have h : IdentDistrib (anchorScore N t 0 0) (anchorScore M t 0 0) P Q :=
    (field_law q hn hm).comp (read_output 0 (initialWindow t) 0)
  have e : anchorMean P N t 0 = anchorMean Q M t 0 := h.integral_eq
  unfold anchorMad
  rw [e]
  exact (h.comp (show Measurable (fun x : ℝ => |x - anchorMean Q M t 0|) from
    by fun_prop)).integral_eq

lemma mean_le (hi : Inputs.{u}) (hn : Clocks P N) (t : Time) (a : ℝ) :
    anchorMean P N t a ≤ t * anchorSpeed P N a := by
  obtain ⟨_,laws⟩ := hi.2.1.2.1
  obtain ⟨e,_,h,_⟩ := laws Ω P N hn
  rw [e]
  exact h t a

lemma common_model (hi : Inputs.{u}) : ∃ g L ν, Model.{u} g L ν := by
  obtain ⟨S,ms,Q,hq,M,hm⟩ := clock_example.{u}
  obtain ⟨a,β,C,c,g,ha,_,_,_,laws,strict,att⟩ := hi.2.2.2.2
  obtain ⟨ν,ht,hg,hp⟩ := att 0 (by simpa using ha.le)
  obtain ⟨g',shape⟩ := hi.2.1.2.1
  have eq : g' = g := (shape S Q M hm).1.symm.trans (laws S Q M hm).1
  subst g'
  obtain ⟨_,_,_,_,ev,cv,lip,low⟩ := shape S Q M hm
  refine ⟨g,fun t => anchorMad Q M t 0,ν,?_,ht,hg,hp,cv,lip,ev,?_,by simpa using low 0⟩
  · intro X _ R _ F h
    exact ⟨(laws X R F h).1,mad_eq hi.1 h hm⟩
  intro b hb
  let x := min b a
  have hx : 0 < x := lt_min hb ha
  have hl := (strict.2.2 x (by rw [abs_of_pos hx]; exact hx)
    (by rw [abs_of_pos hx]; linarith [min_le_right b a])).1
  have h := cv.secant_mono (mem_univ 0) (mem_univ x) (mem_univ b)
    hx.ne' hb.ne' (min_le_left b a)
  rw [sub_zero,sub_zero] at h
  exact (div_pos_iff_of_pos_right hb).mp ((div_pos hl hx).trans_le h)

end TetrominoDeposition.Sh.Scales

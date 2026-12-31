/-
Le Chen. I4a, following SQ1 Q4. The common model and law of the anchor field. Book,
Chapter 20. Adapted from Sh/Scales/CommonLaw.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PartsTarget
public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Graphical.Inputs

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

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
    IdentDistrib (fun ω => anchorField (3/4) (N ω)) (fun ω => anchorField (3/4) (M ω)) P Q := by
  have hd : IdentDistrib N M P Q := independent_family hn.2.2.1 hm.2.2.1
    (fun _ => hn.1.eval) (fun _ => hm.1.eval) fun i => site_law hn hm i i
  obtain ⟨f,hf,he⟩ := q.1.1 (3/4) (by constructor <;> norm_num)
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
    IdentDistrib (Upright.field N t a i) (Upright.field N t a 0) P P := by
  have hd := (q.2.2.2.2.1 (3/4) (by constructor <;> norm_num) Ω P N hn).1 i
  unfold Upright.field
  simpa only [Function.comp_def,shift,zero_add,anchorField] using
    hd.comp (read_output 0 (initialWindow t) a)

lemma flat_two (q : AnchorLayer.{u}) (hn : Clocks P N) (t : Time) :
    MemLp (Upright.field N t 0 0) 2 P := by
  obtain ⟨_,_,m⟩ := q.2.2.2.1.1 2 (span (initialWindow t))
  unfold Upright.field
  simpa using
    ((m (3/4) (by constructor <;> norm_num) Ω P N hn (initialWindow t) le_rfl).1 0 .output 0).1

lemma mad_eq (q : AnchorLayer.{u}) (hn : Clocks P N)
    {S : Type u} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {M : S → Counts} (hm : Clocks Q M) (t : Time) :
    Upright.Growth.mad P N t 0 = Upright.Growth.mad Q M t 0 := by
  have h : IdentDistrib (Upright.field N t 0 0) (Upright.field M t 0 0) P Q :=
    (field_law q hn hm).comp (read_output 0 (initialWindow t) 0)
  have e : Upright.Growth.mean P N t 0 = Upright.Growth.mean Q M t 0 := h.integral_eq
  unfold Upright.Growth.mad
  rw [e]
  exact (h.comp (show Measurable (fun x : ℝ => |x - Upright.Growth.mean Q M t 0|) from
    by fun_prop)).integral_eq

lemma mean_le (hi : Inputs.{u}) (hn : Clocks P N) (t : Time) (a : ℝ) :
    Upright.Growth.mean P N t a ≤ t * Upright.Growth.speed P N a := by
  obtain ⟨_,laws⟩ := speed_laws hi
  obtain ⟨e,_,h,_⟩ := laws Ω P N hn
  rw [e]
  exact h t a

lemma common_model (hi : Inputs.{u}) : ∃ g L ν, Model.{u} g L ν := by
  obtain ⟨S,ms,Q,hq,M,hm⟩ := clock_example.{u}
  obtain ⟨a,β,C,c,g,ha,_,_,_,laws,strict,att⟩ := hi.2.2.2.2
  obtain ⟨ν,ht,hg,hp⟩ := att 0 (by simpa using ha.le)
  obtain ⟨g',shape⟩ := speed_laws hi
  have eq : g' = g := (shape S Q M hm).1.symm.trans (laws S Q M hm).1
  subst g'
  obtain ⟨_,_,_,_,ev,cv,lip,low⟩ := shape S Q M hm
  refine ⟨g,fun t => Upright.Growth.mad Q M t 0,ν,?_,ht,hg,hp,cv,lip,ev,?_,low⟩
  · intro X _ R _ F h
    exact ⟨(laws X R F h).1,mad_eq hi.1 h hm⟩
  intro b hb
  let x := min b a
  have hx : 0 < x := lt_min hb ha
  have hx' : x ≤ a := min_le_right _ _
  have hp : x ∈ Icc (-(4*a)) (4*a) := by constructor <;> linarith
  have hn : -x ∈ Icc (-(4*a)) (4*a) := by constructor <;> linarith
  have hmid := strict.1.2 hp hn (by linarith)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simp only [smul_eq_mul,ev, mul_neg, add_neg_cancel] at hmid
  have hl : 0 < g x - g 0 := by linarith
  have h := cv.secant_mono (mem_univ 0) (mem_univ x) (mem_univ b)
    hx.ne' hb.ne' (min_le_left b a)
  rw [sub_zero,sub_zero] at h
  exact (div_pos_iff_of_pos_right hb).mp ((div_pos hl hx).trans_le h)

end TetrominoDeposition.Sh.UprightScales

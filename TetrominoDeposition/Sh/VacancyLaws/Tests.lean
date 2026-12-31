/- Le Chen. X1b. Read an adjacent merger from the two whole-horizon optimizers. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.Trial
public import TetrominoDeposition.Sh.Anchor.Reader
public import TetrominoDeposition.Exchange.PriceTable.InsertGood
public import TetrominoDeposition.Exchange.PriceTable.MeetingReg

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open Exchange.PriceIdentity MeasureTheory
namespace Observe

variable {E : Type*} [MeasurableSpace E] {G : Set E}

open CuttingPlanarity Exchange.PriceTable

lemma selected (T : Time) (A : Sources) :
    ∃ f : Counts × Face → ℤ, Measurable f ∧ ∀ n, good n → ∀ p,
      extreme n A (pre T) (post 0) true p → ∀ t ≤ T,
      f (n,t,false) = p.site (pre t) ∧ f (n,t,true) = p.site (post t) := by
  obtain ⟨f,hf,ef⟩ := reader_of_extremes extremes A true
  refine ⟨fun z => f (z.1,(T,false),(0,true),z.2),
    hf.comp (measurable_fst.prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_snd))),?_⟩
  intro n hn p hp t ht
  obtain ⟨q,hq,eq⟩ := ef n hn (T,false) (0,true) (whole T)
  have hi := (span_pre ht).2.2.1
  have hu : pre t ∈ Icc (pre T) (post 0) := ⟨hi,(pre_le_post _).trans (post_zero _)⟩
  have hv : post t ∈ Icc (pre T) (post 0) := ⟨hi.trans (pre_le_post _),post_zero _⟩
  exact ⟨(eq (t,false) (on_path hq.1.1 (pre_layer _ _) hu)).trans
    (right_site hq hp (pre_layer _ _) hu),
    (eq (t,true) (on_path hq.1.1 (post_layer _ _) hv)).trans
    (right_site hq hp (post_layer _ _) hv)⟩

lemma merge_reader (T : Time) (A B : Sources) (i : ℤ) :
    ∃ S : Set (Counts × Time), MeasurableSet S ∧ ∀ n, good n → ∀ t ≤ T,
      ((n,t) ∈ S ↔ ∃ p q, rightPair n T A B p q ∧ mergeAt p q t i) := by
  obtain ⟨f,hf,ef⟩ := selected T A
  obtain ⟨g,hg,eg⟩ := selected T B
  have hm (b : Bool) : Measurable fun z : Counts × Time => (z.1,z.2,b) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  refine ⟨_,(measurableSet_eq_fun (hf.comp (hm false)) (measurable_const (a := i))).inter
    ((measurableSet_eq_fun (hg.comp (hm false)) (measurable_const (a := i+1))).inter
    (measurableSet_eq_fun (hf.comp (hm true)) (hg.comp (hm true)))),?_⟩
  intro n hn t ht
  change f (n,t,false) = i ∧ g (n,t,false) = i+1 ∧ f (n,t,true) = g (n,t,true) ↔ _
  have key (p q) (h : rightPair n T A B p q) :
      (f (n,t,false) = i ∧ g (n,t,false) = i+1 ∧ f (n,t,true) = g (n,t,true)) ↔
      mergeAt p q t i := by
    rw [(ef n hn p h.1 t ht).1,(eg n hn q h.2 t ht).1,
        (ef n hn p h.1 t ht).2,(eg n hn q h.2 t ht).2]
    rfl
  constructor
  · obtain ⟨p,hp⟩ := extreme_exists hn (whole T) true A
    obtain ⟨q,hq⟩ := extreme_exists hn (whole T) true B
    exact fun h => ⟨p,q,⟨hp,hq⟩,(key p q ⟨hp,hq⟩).mp h⟩
  rintro ⟨p,q,h,hm⟩
  exact (key p q h).mpr hm

-- Evaluation proof as in Bar/Meeting.addRing_meas.
lemma addRing_meas (j : ℤ) : Measurable fun p : Time × Counts => Ages.Insert.addRing j p.1 p.2 := by
  refine .of_eval fun i => .of_eval fun t => ?_
  have h : Measurable fun p : Time × Counts => p.2 i t := by fun_prop
  refine h.add (Measurable.ite ?_ measurable_const measurable_const)
  exact (MeasurableSet.const (i = j)).inter (measurableSet_le measurable_fst measurable_const)

lemma ringRel {N : E → Counts} {t : E → Time} (hn : Measurable N)
    (ht : Measurable t) (hg : ∀ z ∈ G, good (N z)) (i : ℤ) :
    RelMeas G (fun z => ring (N z) i (t z)) :=
  ⟨_, MeetingR.ringRead_meas.preimage (((measurable_pi_apply i).comp hn).prodMk ht),
    fun z hz => MeetingR.ring_read (hg z hz).1 i _⟩

lemma testRel (T : Time) (A B : Sources) (i j : ℤ) :
    RelMeas (zone T) (fun z => test z.1 T A B (z.2.1,i) j) := by
  let t : Trial → Time := fun z => T - z.2.1.toNNReal
  have ht : Measurable t :=
    measurable_const.sub (continuous_real_toNNReal.measurable.comp measurable_snd.fst)
  have quiet : RelMeas (zone T) (fun z => ∀ k, ¬ ring z.1 k (t z)) :=
    relMeas_all fun k => (ringRel (G := zone T) measurable_fst ht (fun _ h => h.1) k).not
  obtain ⟨U,hU,eU⟩ := quiet
  obtain ⟨S,hS,eS⟩ := merge_reader T A B i
  have hD : MeasurableSet {z : Trial | z.2.1 ∈ Ioo 0 (T:ℝ)} :=
    measurableSet_Ioo.preimage measurable_snd.fst
  refine ⟨_, hD.inter (hU.inter (hS.preimage
    (((addRing_meas j).comp (ht.prodMk measurable_fst)).prodMk ht))),?_⟩
  intro z hz
  refine and_congr_right fun ha => ?_
  rw [mem_inter_iff,← eU z hz]
  refine and_congr_right fun hq => ?_
  have hp : 0 < t z := tsub_pos_of_lt (by
    change z.2.1.toNNReal < T
    exact_mod_cast (show (z.2.1.toNNReal:ℝ) < T by rw [Real.coe_toNNReal z.2.1 ha.1.le]; exact ha.2))
  exact (eS _ (InsertChain.good_addRing (z := j) hz.1 hp hq) _ tsub_le_self).symm

lemma yVersion (T : Time) (A B : Sources) (i : ℤ) :
    Version T (fun n a _ => Y n T A B (a,i)) := by
  obtain ⟨U,hU,eU⟩ := testRel T A B i i
  obtain ⟨V,hV,eV⟩ := testRel T A B i (i+1)
  have h (W : Set Trial) (hW : MeasurableSet W) :
      Measurable (fun z => if z ∈ W then (1:ℝ) else 0) :=
    Measurable.ite hW measurable_const measurable_const
  refine toVersion ((h U hU).add (h V hV)) ?_
  intro z hz
  simp only [Y,Pi.add_apply,eU z hz,eV z hz]

end Observe

end TetrominoDeposition.Sh.Vacancy

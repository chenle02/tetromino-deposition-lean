/-
Le Chen. The words of the clocks of a box: proof of `JarWordLaw`. Book, Chapter 13. It follows
Cell/JointLetters.lean and Cell/SmallSchedule.lean, with the marks of the catalogue.
-/
module

public import TetrominoDeposition.EveryJar.ClockWords
public import TetrominoDeposition.Cell.PairedWordsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.EveryJar

open Graphical Cell Cell.Competition

universe v

namespace Clock

/-! ### The launches of the box -/

lemma jar_box_reads {n : Counts} (hn : regular n) (d : ℤ) (L : ℕ) [NeZero L] (B : Marks)
    (t : Time) : JarReads d (d + L) n B t ((jarSegment d L n B t).map (jarLocate d)) := by
  refine ⟨_, return_schedule (d := d) (scheduleAt_spec L (regular_shift hn d) t), ?_⟩
  simp only [scheduleAt, bitShift, jarSegment, jarLocate, List.map_reverse, List.map_map,
    comp_def, jarStream, jarLabels, jarShiftMarks, jarCount, keyAt, chosen, combined]
  simp only [add_comm d]

lemma jarOrdinary_filter (d : ℤ) {L : ℕ} (w : List (JarLabel L)) :
    jarOrdinary (w.map (jarDecode d)) =
      (w.map (jarLocate d)).filter fun z => decide (z.1 < d + L - 1) := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    unfold jarOrdinary at *
    by_cases h : z.1.val + 1 < L
    · have e : d + (z.1.val : ℤ) < d + L - 1 := by omega
      simp only [List.map_cons, List.filterMap_cons, List.filter_cons, jarDecode, jarLocate,
        ite_eq_left h, Option.map_some, decide_eq_true e, ite_true, ih]
    · have e : ¬ d + (z.1.val : ℤ) < d + L - 1 := by omega
      simp only [List.map_cons, List.filterMap_cons, List.filter_cons, jarDecode, jarLocate,
        ite_eq_right h, Option.map_none, decide_eq_false e, Bool.false_eq_true, ite_false, ih]

lemma jar_ordinary_reads {n : Counts} (hn : regular n) (d : ℤ) (L : ℕ) [NeZero L] (B : Marks)
    (t : Time) :
    JarReads d (d + L - 1) n B t (jarOrdinary ((jarSegment d L n B t).map (jarDecode d))) := by
  rw [jarOrdinary_filter]
  obtain ⟨J, hJ, e⟩ := jar_box_reads hn d L B t
  rw [← e]
  refine ⟨J.filter fun z => decide (z.1 < d + L - 1), ⟨fun z => ?_, hJ.2.filter _⟩, ?_⟩
  · simp only [List.mem_filter, hJ.1, Finset.mem_Ico, decide_eq_true_eq]
    omega
  · rw [List.filter_map]
    rfl

/-! ### The law of the labels -/

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
/-- The clocks and marks seen from d are again clocks and marks. -/
lemma jar_inputs_shift (h : Inputs μ P N B) (d : ℤ) :
    Inputs μ P (fun ω => shift d (N ω)) (fun ω => jarShiftMarks d (B ω)) := by
  obtain ⟨⟨hm, hr, hi, hj, hl⟩, hb, hn, hu, hv⟩ := h
  have hf : Measurable (shift d : Counts → Counts) :=
    Measurable.of_eval fun i => measurable_pi_apply (i + d)
  have hg : Measurable (jarShiftMarks d) :=
    Measurable.of_eval fun p => measurable_pi_apply (bitShift d p)
  exact ⟨⟨hf.comp hm, hr.mono fun ω hw i => hw (i + d),
      hi.precomp (g := fun i => i + d) (fun _ _ => add_right_cancel), fun i => hj (i + d),
      fun i => hl (i + d)⟩, hg.comp hb, hn.comp hf hg, hu.precomp (bitShift_inj d),
      fun p => hv (bitShift d p)⟩

omit [IsProbabilityMeasure P] in
/-- X is independent of (Y, W) if it is independent of Y and (X, Y) is independent of W. -/
lemma jar_attach [IsProbabilityMeasure P] {F G H : Type*} [MeasurableSpace F]
    [MeasurableSpace G] [MeasurableSpace H] {X : Ω → F} {Y : Ω → G} {W : Ω → H}
    (mx : Measurable X) (my : Measurable Y) (mw : Measurable W) (hxy : IndepFun X Y P)
    (hxyw : IndepFun (fun ω => (X ω, Y ω)) W P) : IndepFun X (fun ω => (Y ω, W ω)) P := by
  have hx := hasLaw_map (mx.aemeasurable (μ := P))
  have hy := hasLaw_map (my.aemeasurable (μ := P))
  have hw := hasLaw_map (mw.aemeasurable (μ := P))
  have hyw : IndepFun Y W P := hxyw.comp measurable_snd measurable_id
  refine (indepFun_iff_hasLaw_prodMk_prod hx (hyw.hasLaw_prod hy hw)).mpr ?_
  exact (measurePreserving_prodAssoc (P.map X) (P.map Y) (P.map W)).hasLaw.comp
    (hxyw.hasLaw_prod (hxy.hasLaw_prod hx hy) hw)

/-- The marks at the ranked launches. -/
def jarPicked (A : ℕ → ZMod L) (b : Marks) (k : ℕ) : Mark := b (keyAt A k)

lemma jarPicked_meas :
    Measurable fun p : (ℕ → ZMod L) × Marks => jarPicked p.1 p.2 := by
  refine Measurable.of_eval fun k => ?_
  have he : Measurable fun p : (ℤ × ℕ) × Marks => p.2 p.1 :=
    measurable_from_prod_countable_right fun j => measurable_pi_apply j
  exact he.comp (((key_meas k).comp measurable_fst).prodMk measurable_snd)

/-- For fixed anchors the launches are distinct, so their marks are independent of law μ. -/
lemma jarPicked_law (A : ℕ → ZMod L) :
    MeasurePreserving (jarPicked A) (Measure.infinitePi fun _ : ℤ × ℕ => μ)
      (Measure.infinitePi fun _ : ℕ => μ) := by
  have hm : Measurable (jarPicked A) :=
    jarPicked_meas.comp (measurable_const.prodMk measurable_id)
  have iid : iIndepFun (fun j (b : Marks) => b j) (Measure.infinitePi fun _ : ℤ × ℕ => μ) :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have he : HasLaw (jarPicked A) (Measure.infinitePi fun _ : ℕ => μ)
      (Measure.infinitePi fun _ : ℤ × ℕ => μ) :=
    (iid.precomp (key_inj A)).hasLaw_infinitePi
      (fun k => (eval_preserving μ _).hasLaw) hm.aemeasurable
  exact ⟨hm, he.map_eq⟩

/-- The marks at the ranked launches are independent of all the clocks. -/
lemma jarPicked_joint (L : ℕ) [NeZero L] (h : Inputs μ P N B) :
    let Y := fun ω => jarPicked (chosen L (N ω)) (B ω)
    Ring.IID P μ Y ∧ IndepFun N Y P := by
  intro Y
  let ν := P.map N
  have hm : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff h.1.1.aemeasurable).mpr inferInstance
  have hB : P.map B = Measure.infinitePi fun _ => μ := by
    have e := h.2.2.2.1.map_fun_eq_infinitePi_map (fun _ => h.2.1.eval)
    have he : (fun j => P.map (fun ω => B ω j)) = (fun _ : ℤ × ℕ => μ) :=
      funext fun j => (h.2.2.2.2 j).map_eq
    rw [he] at e
    exact e
  have hc : MeasurePreserving (fun ω => (N ω, B ω)) P
      (ν.prod (Measure.infinitePi fun _ => μ)) := by
    refine ⟨h.1.1.prodMk h.2.1, ?_⟩
    rw [h.2.2.1.map_prod_eq_prod_map_map h.1.1.aemeasurable h.2.1.aemeasurable, hB]
  have hs : MeasurePreserving (fun p : Counts × Marks => (p.1, jarPicked (chosen L p.1) p.2))
      (ν.prod (Measure.infinitePi fun _ => μ)) (ν.prod (Measure.infinitePi fun _ => μ)) := by
    refine (MeasurePreserving.id ν).skew_product (g := fun n => jarPicked (chosen L n))
      (jarPicked_meas.comp (((chosen_meas L).comp measurable_fst).prodMk measurable_snd)) ?_
    exact Eventually.of_forall fun n => (jarPicked_law _).map_eq
  have hj : MeasurePreserving (fun ω => (N ω, Y ω)) P
      (ν.prod (Measure.infinitePi fun _ => μ)) := hs.comp hc
  have hy : MeasurePreserving Y P (Measure.infinitePi fun _ => μ) :=
    measurePreserving_snd.comp hj
  have hn : HasLaw N ν P := hasLaw_map h.1.1.aemeasurable
  have hl (j : ℕ) : HasLaw (fun ω => Y ω j) μ P := ((eval_preserving μ j).comp hy).hasLaw
  exact ⟨⟨hy.measurable, (iIndepFun_iff_hasLaw_Pi_infinitePi hl
    hy.measurable.aemeasurable).mpr hy.hasLaw, hl⟩,
    (indepFun_iff_hasLaw_prodMk_prod hn hy.hasLaw).mpr hj.hasLaw⟩

/-- The labels are independent with the law `jarLabelLaw`, and independent of the counts. -/
lemma jar_labels_iid (L : ℕ) [NeZero L] (h : Inputs μ P N B) :
    let X := fun ω => jarStream (chosen L (N ω)) (B ω)
    Ring.IID P (jarLabelLaw L μ) X ∧ IndepFun (combined L ∘ N) X P := by
  intro X
  let A := chosen L ∘ N
  let Y := fun ω => jarPicked (A ω) (B ω)
  obtain ⟨hy, hi⟩ := jarPicked_joint L h
  obtain ⟨ha, hk⟩ := Ring.uniform_anchors L h
  have ht : IndepFun A Y P := hi.comp (chosen_meas L) measurable_id
  have he : IndepFun (fun ω => ((combined L ∘ N) ω, A ω)) Y P :=
    hi.comp ((combined_meas L).prodMk (chosen_meas L)) measurable_id
  have mg : Measurable fun z : (ℕ → ZMod L) × (ℕ → Mark) => fun k => (z.1 k, z.2 k) :=
    Measurable.of_eval fun _ => measurable_fst.eval.prodMk measurable_snd.eval
  refine ⟨⟨Measurable.of_eval fun k => ha.1.eval.prodMk hy.1.eval,
    join_rows ha.1 hy.1 ha.2.1 hy.2.1 ht, fun k => ?_⟩,
    (jar_attach ((combined_meas L).comp h.1.1) ha.1 hy.1 hk he).comp measurable_id mg⟩
  exact (ht.comp (measurable_pi_apply k) (measurable_pi_apply k)).hasLaw_prod
    (ha.2.2 k) (hy.2.2 k)

end Clock

open Clock

/-- **The finite word law.** -/
theorem jar_word_law : JarWordLaw.{v} := by
  intro d L _
  refine ⟨fun n hn B t => ⟨jar_box_reads hn d L B t, jar_ordinary_reads hn d L B t⟩, ?_⟩
  intro μ _ Ω _ P _ N B h K X
  have hd := jar_inputs_shift h d
  obtain ⟨hx, hi⟩ := jar_labels_iid L hd
  refine ⟨(combined_meas L).comp hd.1.1, hx, hi, fun t => ?_⟩
  have ht := Ring.total_law L hd.1 t
  exact ⟨ht, hx.prefix_joint (hi.comp (measurable_pi_apply t) measurable_id) ht⟩

end TetrominoDeposition.EveryJar

/-
Le Chen. Proof of L:mix-cost, first part: the clocks before an age, those
of a slab and those after it, taken from three independent copies, are again clocks of the
same fraction. The counts are read at rational times and made right continuous, because
regularity of a path is not an event of its record. Book, Chapter 19. Used for the measurable
set of records in E:mix-53.
-/
module

public import TetrominoDeposition.Mix.LocalNoJump
public import TetrominoDeposition.Cell.RestartInputs
public import TetrominoDeposition.Cell.OneCellLaw
public import TetrominoDeposition.Cell.Bits
public import TetrominoDeposition.Cell.PhysicalModulusTarget
public import TetrominoDeposition.Ages.StickyClock
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TetrominoDeposition.Mix.Costs

open Graphical Cell

section Paths

/-- The right-continuous version of the counts, read at rational times. -/
def smooth (n : Counts) : Counts := fun i t => ⨅ q : {q : ℚ // (t:ℝ) < q}, n i (Real.toNNReal q)

lemma smooth_meas : Measurable smooth := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun t => Measurable.iInf fun q => ?_
  exact (measurable_pi_apply (Real.toNNReal (q:ℚ))).comp (measurable_pi_apply i)

instance rational_after (t : Time) : Nonempty {q : ℚ // (t:ℝ) < q} :=
  let ⟨q, hq⟩ := exists_rat_gt (t:ℝ)
  ⟨⟨q, hq⟩⟩

lemma smooth_le (n : Counts) (i : ℤ) {t : Time} {q : ℚ} (h : (t:ℝ) < q) :
    smooth n i t ≤ n i (Real.toNNReal q) :=
  ciInf_le (OrderBot.bddBelow _) (⟨q, h⟩ : {q : ℚ // (t:ℝ) < q})

lemma smooth_eq (n : Counts) (i : ℤ) (t : Time) :
    ∃ q : ℚ, (t:ℝ) < q ∧ smooth n i t = n i (Real.toNNReal q) := by
  obtain ⟨q, hq⟩ := Nat.sInf_mem
    (range_nonempty fun q : {q : ℚ // (t:ℝ) < q} => n i (Real.toNNReal (q:ℚ)))
  exact ⟨q, q.2, hq.symm⟩

lemma smooth_mono (n : Counts) (i : ℤ) : Monotone (smooth n i) := by
  intro s t hst
  obtain ⟨q, hq, h⟩ := smooth_eq n i t
  rw [h]
  exact smooth_le n i ((NNReal.coe_le_coe.2 hst).trans_lt hq)

/-- Right of t the smooth counts are constant for a while. -/
lemma smooth_right (n : Counts) (i : ℤ) (t : Time) :
    ∀ᶠ s in 𝓝[≥] t, smooth n i s = smooth n i t := by
  obtain ⟨q, hq, h⟩ := smooth_eq n i t
  have hq' : t < Real.toNNReal q := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (t.2.trans hq.le)]
    exact hq
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hq')] with s h1 h2
  refine le_antisymm ?_ (smooth_mono n i h1)
  rw [h]
  refine smooth_le n i ?_
  have := NNReal.coe_lt_coe.2 (show s < Real.toNNReal q from h2)
  rwa [Real.coe_toNNReal _ (t.2.trans hq.le)] at this

lemma smooth_cadlag (n : Counts) (i : ℤ) : IsCadlag (smooth n i) where
  isRightContinuous t :=
    (tendsto_congr' ((smooth_right n i t).filter_mono
      (nhdsWithin_mono t Ioi_subset_Ici_self))).2 tendsto_const_nhds
  tendsto_nhdsLT t := ⟨_, (smooth_mono n i).tendsto_nhdsLT t⟩

/-- Monotone right-continuous counts are their smooth version. -/
lemma smooth_self {n : Counts} (hm : ∀ i, Monotone (n i))
    (hr : ∀ i t, ∀ᶠ s in 𝓝[>] t, n i s = n i t) : smooth n = n := by
  funext i t
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hr i t)
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 (show t < u from hu))
    have h0 : (0:ℝ) ≤ q := t.2.trans h1.le
    have h3 : Real.toNNReal q ∈ Ioo t u := by
      rw [mem_Ioo, ← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ h0]
      exact ⟨h1, h2⟩
    exact (smooth_le n i h1).trans_eq (h h3)
  · obtain ⟨q, hq, h⟩ := smooth_eq n i t
    rw [h]
    refine hm i ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (t.2.trans hq.le)]
    exact hq.le

end Paths

section Glue

/-- The record that is u up to the time a and then runs through w. -/
def glue (a : Time) (u w : Catalogue) : Catalogue :=
  (fun i t => if t ≤ a then u.1 i t else u.1 i a + w.1 i (t - a),
    fun p => if p.2 < u.1 p.1 a then u.2 p else w.2 (p.1, p.2 - u.1 p.1 a))

lemma read_meas {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Counts} (h : Measurable f) (i : ℤ)
    (t : Time) : Measurable fun x => f x i t :=
  (measurable_pi_apply t).comp ((measurable_pi_apply i).comp h)

lemma glue_meas (a : Time) : Measurable fun p : Catalogue × Catalogue => glue a p.1 p.2 := by
  refine Measurable.prodMk (Measurable.of_eval fun i => Measurable.of_eval fun t => ?_)
    (Measurable.of_eval fun j => ?_)
  · by_cases h : t ≤ a
    · simp only [h, ite_true]
      exact read_meas (measurable_fst.comp measurable_fst) i t
    · simp only [h, ite_false]
      exact (read_meas (measurable_fst.comp measurable_fst) i a).add
        (read_meas (measurable_fst.comp measurable_snd) i (t - a))
  · refine Measurable.ite (measurableSet_lt measurable_const measurable_fst.fst.eval.eval)
      measurable_fst.snd.eval ?_
    have h : Measurable fun x : Marks × ℕ => x.1 (j.1, j.2 - x.2) :=
      measurable_from_prod_countable_left fun k =>
        measurable_pi_apply (j.1, j.2 - k)
    exact h.comp (measurable_snd.snd.prodMk measurable_fst.fst.eval.eval)

/-- Only the part of u up to a is read. -/
lemma glue_cut (a : Time) (u w : Catalogue) : glue a (atCut a u) w = glue a u w := by
  refine Prod.ext (funext₂ fun i t => ?_) (funext fun p => ?_)
  · by_cases h : t ≤ a <;> simp [glue, atCut, stopped, h]
  · by_cases h : p.2 < u.1 p.1 a <;> simp [glue, atCut, stopped, h]

lemma glue_self {z : Catalogue} (hz : ∀ i, Monotone (z.1 i)) (a : Time) :
    glue a z (resumeAt a z) = z := by
  refine Prod.ext (funext₂ fun i t => ?_) (funext fun p => ?_)
  · by_cases h : t ≤ a
    · simp [glue, h]
    · have h' := (not_le.1 h).le
      simp [glue, h, resumeAt, add_tsub_cancel_of_le h', Nat.add_sub_cancel' (hz i h')]
  · by_cases h : p.2 < z.1 p.1 a
    · simp [glue, h]
    · simp [glue, h, resumeAt, Nat.add_sub_cancel' (not_lt.1 h)]

lemma cut_glue (a : Time) (u w : Catalogue) : atCut a (glue a u w) = atCut a u := by
  refine Prod.ext (funext₂ fun i t => ?_) (funext fun p => ?_)
  · simp [glue, atCut, stopped]
  · by_cases h : p.2 < u.1 p.1 a <;> simp [glue, atCut, stopped, h]

lemma resume_glue (a : Time) (u : Catalogue) {w : Catalogue} (hw : ∀ i, w.1 i 0 = 0) :
    resumeAt a (glue a u w) = w := by
  refine Prod.ext (funext₂ fun i t => ?_) (funext fun p => ?_)
  · rcases eq_zero_or_pos t with rfl | h
    · simp [glue, resumeAt, hw]
    · simp [glue, resumeAt, h.ne']
  · simp [glue, resumeAt]

lemma glue_mono {a : Time} {u w : Catalogue} (hu : ∀ i, Monotone (u.1 i))
    (hw : ∀ i, Monotone (w.1 i)) (i : ℤ) : Monotone ((glue a u w).1 i) := by
  intro s t hst
  by_cases ht : t ≤ a
  · simpa [glue, ht, hst.trans ht] using hu i hst
  · by_cases hs : s ≤ a
    · simpa [glue, ht, hs] using (hu i hs).trans (Nat.le_add_right _ _)
    · simpa [glue, ht, hs] using hw i (tsub_le_tsub_right hst a)

lemma glue_right {a : Time} {u w : Catalogue} (h0 : ∀ i, w.1 i 0 = 0)
    (hu : ∀ i t, ∀ᶠ s in 𝓝[>] t, u.1 i s = u.1 i t)
    (hw : ∀ i t, ∀ᶠ s in 𝓝[>] t, w.1 i s = w.1 i t) (i : ℤ) (t : Time) :
    ∀ᶠ s in 𝓝[>] t, (glue a u w).1 i s = (glue a u w).1 i t := by
  rcases lt_or_ge t a with h | h
  · filter_upwards [hu i t, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with s h1 h2
    simp [glue, h.le, (show s < a from h2).le, h1]
  · have e : (glue a u w).1 i t = u.1 i a + w.1 i (t - a) := by
      rcases h.eq_or_lt with rfl | h
      · simp [glue, h0]
      · simp [glue, h.not_ge]
    have c : Tendsto (fun s : Time => s - a) (𝓝[>] t) (𝓝[>] (t - a)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_id.sub continuous_const).tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact tsub_lt_tsub_right_of_le h hs
    filter_upwards [c.eventually (hw i (t - a)), self_mem_nhdsWithin] with s h1 h2
    rw [e]
    simp [glue, (h.trans_lt h2).not_ge, h1]

end Glue

section Law

variable {α : unitInterval} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- Clocks with good paths and the joint law of marked clocks are marked clocks. -/
theorem clocks_same {N : Ω → Counts} {B : Ω → Bits} {N' : Ω' → Counts} {B' : Ω' → Bits}
    (h : MarkedClocks α P N B) (hN : Measurable N') (hB : Measurable B')
    (law : P'.map (fun ω => (N' ω, B' ω)) = P.map fun ω => (N ω, B ω))
    (path : ∀ᵐ ω ∂P', ∀ i, N' ω i 0 = 0 ∧ Monotone (N' ω i) ∧ IsCadlag (N' ω i)) :
    MarkedClocks α P' N' B' := by
  let Q := P.map fun ω => (N ω, B ω)
  have hm : Measurable fun ω => (N ω, B ω) := h.1.1.prodMk h.2.1
  have hm' : Measurable fun ω => (N' ω, B' ω) := hN.prodMk hB
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have g : MeasurePreserving (fun ω => (N ω, B ω)) P Q := ⟨hm, rfl⟩
  have g' : MeasurePreserving (fun ω => (N' ω, B' ω)) P' Q := ⟨hm', law⟩
  have vN (i : ℤ) (t : Time) : Measurable fun z : Counts × Bits => z.1 i t :=
    measurable_fst.eval.eval
  have vB (j : ℤ × ℕ) : Measurable fun z : Counts × Bits => z.2 j := measurable_snd.eval
  obtain ⟨⟨-, -, h3, h4, h5⟩, -, h7, h8, h9⟩ := h
  refine ⟨⟨hN, path, ?_, fun i k τ hτ => ?_, fun i s t hst => ⟨?_, ?_⟩⟩, hB, ?_, ?_,
    fun j => ⟨?_, ?_⟩⟩
  · exact (family_through g' (X := fun i z => z.1 i) fun i => measurable_fst.eval).2
      ((family_through g (X := fun i z => z.1 i) fun i => measurable_fst.eval).1 h3)
  · exact (family_through g'
      (X := fun (j : Fin k) z => z.1 i (τ j.succ) - z.1 i (τ j.castSucc))
      fun j => (vN i _).sub (vN i _)).2 ((family_through g
        (X := fun (j : Fin k) z => z.1 i (τ j.succ) - z.1 i (τ j.castSucc))
        fun j => (vN i _).sub (vN i _)).1 (h4 i k τ hτ))
  · exact (((vN i t).sub (vN i s)).comp hm').aemeasurable
  · exact (map_through g' ((vN i t).sub (vN i s))).trans
      ((map_through g ((vN i t).sub (vN i s))).symm.trans (h5 i s t hst).map_eq)
  · exact (pair_through g' measurable_fst measurable_snd).2
      ((pair_through g measurable_fst measurable_snd).1 h7)
  · exact (family_through g' (X := fun j z => z.2 j) vB).2
      ((family_through g (X := fun j z => z.2 j) vB).1 h8)
  · exact ((vB j).comp hm').aemeasurable
  · exact (map_through g' (vB j)).trans ((map_through g (vB j)).symm.trans (h9 j).map_eq)

end Law

section Copy

open Ages (Diagram)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The record of all clocks and marks. -/
def whole (ω : S) : Catalogue := (X.N ω, marks (X.B ω))

lemma whole_meas : Measurable (whole X) := X.clocks.1.1.prodMk (marks_meas.comp X.clocks.2.1)

/-- The record of the clocks after the time a and up to a + D. -/
def slabAt (a D : Time) (ω : S) : Catalogue := modSlab (X.N ω) (marks (X.B ω)) a (a + D)

omit [MeasurableSpace S] in
lemma slab_cut (z : Catalogue) (a D : Time) :
    modSlab z.1 z.2 a (a + D) = atCut D (resumeAt a z) := by
  refine Prod.ext (funext₂ fun i t => ?_) (funext fun p => ?_)
  · simp [modSlab, atCut, stopped, resumeAt, min_add_add_left]
  · simp [modSlab, atCut, stopped, resumeAt, lt_tsub_iff_left]

omit [MeasurableSpace S] in
lemma cut_twice (z : Catalogue) (a : Time) : atCut a (atCut a z) = atCut a z := by
  refine Prod.ext (funext₂ fun i t => ?_) (funext fun p => ?_)
  · simp [atCut, stopped]
  · by_cases h : p.2 < z.1 p.1 a <;> simp [atCut, stopped, h]

lemma slabAt_meas (a D : Time) : Measurable (slabAt X a D) :=
  (resume_meas a).comp ((atCut_meas (a + D)).comp (whole_meas X))

lemma good_ae : ∀ᵐ ω ∂X.law, good (X.N ω) := (depth_and_good X.clocks.1).2

lemma whole_cut (a : Time) : X.law.map (cutPair a ∘ whole X) =
    (X.law.map (atCut a ∘ whole X)).prod (X.law.map (whole X)) :=
  cut_joint (cell_inputs X.clocks) a

/-- The law of the record after a is the law of the whole record. -/
lemma resume_whole (a : Time) : X.law.map (resumeAt a ∘ whole X) = X.law.map (whole X) := by
  have m := (atCut_meas a).comp (whole_meas X)
  have := (Measure.isProbabilityMeasure_map_iff (μ := X.law) m.aemeasurable).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := X.law)
    (whole_meas X).aemeasurable).mpr inferInstance
  have e := congrArg (Measure.map Prod.snd) (whole_cut X a)
  rw [Measure.map_map measurable_snd ((cutPair_meas a).comp (whole_meas X))] at e
  rw [Measure.map_snd_prod, measure_univ, one_smul] at e
  exact e

/-- One gluing: the time up to a from one source, the time after a from another. -/
lemma glue_law {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (a : Time)
    {u : Ω₁ → Catalogue} {w : Ω₂ → Catalogue} (hu : Measurable u) (hw : Measurable w)
    (h₁ : P₁.map (atCut a ∘ u) = X.law.map (atCut a ∘ whole X))
    (h₂ : P₂.map w = X.law.map (whole X)) :
    (P₁.prod P₂).map (fun p => glue a (u p.1) (w p.2)) = X.law.map (whole X) := by
  have mu := (atCut_meas a).comp hu
  have e : (fun p : Ω₁ × Ω₂ => glue a (u p.1) (w p.2)) =
      (fun p : Catalogue × Catalogue => glue a p.1 p.2) ∘ Prod.map (atCut a ∘ u) w :=
    funext fun p => (glue_cut a _ _).symm
  rw [e, ← Measure.map_map (glue_meas a) (mu.prodMap hw), ← Measure.map_prod_map _ _ mu hw, h₁,
    h₂, ← whole_cut X a,
    Measure.map_map (glue_meas a) ((cutPair_meas a).comp (whole_meas X))]
  refine Measure.map_congr ((good_ae X).mono fun ω h => ?_)
  exact (glue_cut a _ _).trans (glue_self (z := whole X ω) (fun i => (h.1 i).2.1) a)

/-- The three copies: the time up to a from the first, the slab from the second, the time after the
slab from the third. -/
def copyRecord (a D : Time) (p : S × Catalogue × S) : Catalogue :=
  glue a (whole X p.1) (glue D p.2.1 (whole X p.2.2))

/-- The law of the three copies. -/
def copyLaw (a D : Time) : Measure (S × Catalogue × S) :=
  X.law.prod ((X.law.map (slabAt X a D)).prod X.law)

instance slab_prob (a D : Time) : IsProbabilityMeasure (X.law.map (slabAt X a D)) :=
  (Measure.isProbabilityMeasure_map_iff (slabAt_meas X a D).aemeasurable).mpr inferInstance

instance copy_prob (a D : Time) : IsProbabilityMeasure (copyLaw X a D) := by
  unfold copyLaw; infer_instance

lemma inner_meas (D : Time) :
    Measurable fun p : Catalogue × S => glue D p.1 (whole X p.2) :=
  (glue_meas D).comp (measurable_fst.prodMk ((whole_meas X).comp measurable_snd))

lemma copyRecord_meas (a D : Time) : Measurable (copyRecord X a D) :=
  (glue_meas a).comp (((whole_meas X).comp measurable_fst).prodMk
    ((inner_meas X D).comp measurable_snd))

theorem copy_law (a D : Time) :
    (copyLaw X a D).map (copyRecord X a D) = X.law.map (whole X) := by
  refine glue_law X a (whole_meas X) (inner_meas X D) rfl ?_
  refine glue_law X D measurable_id (whole_meas X) ?_ rfl
  have hs : atCut D ∘ slabAt X a D = atCut D ∘ (resumeAt a ∘ whole X) := funext fun ω => by
    change atCut D (modSlab (whole X ω).1 (whole X ω).2 a (a + D)) = _
    rw [slab_cut, cut_twice]
    rfl
  rw [Function.comp_id, Measure.map_map (atCut_meas D) (slabAt_meas X a D), hs,
    ← Measure.map_map (atCut_meas D) ((resume_meas a).comp (whole_meas X)), resume_whole,
    Measure.map_map (atCut_meas D) (whole_meas X)]

lemma counts_right {n : Counts} (h : regular n) (i : ℤ) (t : Time) :
    ∀ᶠ s in 𝓝[>] t, n i s = n i t :=
  ((h i).2.2.1.isRightContinuous t).eventually ((isOpen_discrete {n i t}).mem_nhds rfl)

/-- The clocks of the three copies. -/
def copies (a D : Time) : Diagram (S × Catalogue × S) where
  α := X.α
  pos := X.pos
  law := copyLaw X a D
  prob := copy_prob X a D
  N p := smooth (copyRecord X a D p).1
  B p := project (copyRecord X a D p).2
  clocks := by
    have m := copyRecord_meas X a D
    refine clocks_same X.clocks (smooth_meas.comp (measurable_fst.comp m))
      (project_measurable.comp (measurable_snd.comp m)) ?_ ?_
    · have r : Measurable fun z : Catalogue => (smooth z.1, project z.2) :=
        (smooth_meas.comp measurable_fst).prodMk (project_measurable.comp measurable_snd)
      refine (Measure.map_map r m).symm.trans ?_
      rw [copy_law, Measure.map_map r (whole_meas X)]
      refine Measure.map_congr ((good_ae X).mono fun ω h => ?_)
      exact Prod.ext (smooth_self (fun i => (h.1 i).2.1) (counts_right h.1)) rfl
    · have hz : MeasurableSet {z : Catalogue | ∀ i, smooth z.1 i 0 = 0} := by
        rw [ofPred_forall]
        exact MeasurableSet.iInter fun i =>
          (((measurable_pi_apply (0:Time)).comp ((measurable_pi_apply i).comp
            (smooth_meas.comp measurable_fst))) (measurableSet_singleton 0))
      have h0 : ∀ᵐ z ∂(copyLaw X a D).map (copyRecord X a D), ∀ i, smooth z.1 i 0 = 0 := by
        rw [copy_law, ae_map_iff (whole_meas X).aemeasurable hz]
        filter_upwards [good_ae X] with ω h i
        have := congrFun₂ (smooth_self (fun i => (h.1 i).2.1) (counts_right h.1)) i 0
        exact this.trans (h.1 i).1
      filter_upwards [ae_of_ae_map m.aemeasurable h0] with p h i
      exact ⟨h i, smooth_mono _ i, smooth_cadlag _ i⟩

end Copy

end TetrominoDeposition.Mix.Costs

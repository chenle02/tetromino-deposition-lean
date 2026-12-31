/- Le Chen. T:sh-order. -/
module

public import TetrominoDeposition.Sh.AnchorReading
public import TetrominoDeposition.Cell.Uncoloured
public import TetrominoDeposition.Cell.ReflectInputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Anchor

open Graphical Cell

variable {n : Counts} {ρ u v : ℝ} {w : Window} {x y z : ℤ} {side : EndFixed}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

omit [IsProbabilityMeasure P] in
lemma plain_inputs (h : Clocks P N) (g : Mark) :
    Inputs (Measure.dirac g) P N (fun _ _ => g) := by
  have : IsProbabilityMeasure P := h.2.2.1.isProbabilityMeasure
  refine ⟨h,measurable_const,indepFun_const_right _ _,?_,fun _ => ?_⟩
  · obtain ⟨f,hf⟩ := Countable.exists_injective_nat (ℤ × ℕ)
    exact (h.2.2.1.precomp (Int.ofNat_injective.comp hf)).comp (fun _ _ => g)
      (fun _ => measurable_const)
  · exact hasLaw_dirac_iff.mpr (ae_of_all _ fun _ => rfl)

lemma full_marked (h : Clocks P N) : MarkedClocks 1 P N (fun _ => full) :=
  all_true (plain_inputs h (cell true))

/-! ### Laws of the counts -/

lemma shift_clocks (h : Clocks P N) (d : ℤ) : Clocks P (fun ω => shift d (N ω)) :=
  (shifted_inputs (full_marked h) d).1

lemma reflect_clocks (h : Clocks P N) : Clocks P (fun ω => reflectCounts (N ω)) :=
  (reflect_inputs (full_marked h)).1

lemma shift_same (h : Clocks P N) (d : ℤ) :
    IdentDistrib (fun ω => shift d (N ω)) N P P :=
  (catalogue_input_shift (plain_inputs h (cell true)) d).comp measurable_fst

lemma reflect_same (h : Clocks P N) : IdentDistrib (fun ω => reflectCounts (N ω)) N P P :=
  (spatial_record_law (full_marked h)).comp measurable_fst

/-- The counts up to a fixed cut and after it. -/
lemma cut_same (h : Clocks P N) (a : Time) :
    IndepFun (fun ω => cutCounts a (N ω)) (fun ω => elapsed a (N ω)) P ∧
      IdentDistrib (fun ω => elapsed a (N ω)) N P P := by
  obtain ⟨hi,hd⟩ := cut_inputs (plain_inputs h (cell true)) a
  exact ⟨hi.comp measurable_fst measurable_fst,hd.comp measurable_fst⟩

lemma field_ae (hρ : ρ ∈ Icc (0 : ℝ) 1) (h : Clocks P N) :
    (fun ω => readField ρ (N ω)) =ᵐ[P] fun ω => anchorField ρ (N ω) :=
  (search_event h).mono fun _ e => readField_eq hρ e.1 e.2

omit [IsProbabilityMeasure P] in
/-- Equality in law of the counts passes to every reading of the counts. -/
lemma law_of_read {β : Type*} [MeasurableSpace β] {f : Counts → β} (hf : Measurable f)
    {M : Ω → Counts} {X Y : Ω → β} (h : IdentDistrib M N P P)
    (hX : (fun ω => f (M ω)) =ᵐ[P] X) (hY : (fun ω => f (N ω)) =ᵐ[P] Y) :
    IdentDistrib X Y P P := by
  have e := h.comp hf
  exact (IdentDistrib.of_ae_eq e.aemeasurable_fst hX).symm.trans
    (e.trans (IdentDistrib.of_ae_eq e.aemeasurable_snd hY))

lemma field_shift (hρ : ρ ∈ Icc (0 : ℝ) 1) (d : ℤ) :
    anchorField ρ (shift d n) = shift d (anchorField ρ n) := by
  funext z w
  refine Prod.ext (funext fun i => ?_) (funext fun side => funext fun u => ?_)
  · change pairValue ρ (shift d n) w (z+i) z = pairValue ρ n w (z+d+i) (z+d)
    rw [pair_shift,add_right_comm]
  · change score ρ (shift d n) full z w side u = score ρ n full (z+d) w side u
    rw [score_top hρ,score_top hρ]
    congr 1
    funext i
    rw [fan,fan,pair_shift]
    cases side <;> simp only [EndFixed.start,EndFixed.finish,add_right_comm]

lemma top_neg (f : ℤ → ℝ) (v : ℝ) : peak (fun i => f (-i)) v = peak f (-v) := by
  unfold peak
  congr 1
  ext a
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨-i,h,by push_cast; ring⟩
  · rintro ⟨i,h,rfl⟩
    exact ⟨-i,by simpa using h,by simp⟩

lemma field_reflect (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    anchorField ρ (reflectCounts n) = reflectField (anchorField ρ n) := by
  funext z w
  refine Prod.ext (funext fun i => ?_) (funext fun side => funext fun u => ?_)
  · change pairValue ρ (reflectCounts n) w (z+i) z = pairValue ρ n w (-z+-i) (-z)
    rw [pair_reflect,neg_add]
  · change score ρ (reflectCounts n) full z w side u = score ρ n full (-z) w side (-u)
    rw [score_top hρ,score_top hρ,show slope side (-u) = -slope side u by cases side <;> rfl,
      ← top_neg]
    congr 1
    funext i
    rw [fan,fan,pair_reflect]
    cases side <;> simp only [EndFixed.start,EndFixed.finish,neg_add]

theorem anchorLaws.{v} : AnchorLaws.{v} := by
  intro ρ hρ S _ P _ N h X
  have hρ := unit_mem hρ
  have hX := field_ae hρ h
  refine ⟨fun d => ?_,fun a => ?_,?_,fun w x y => ?_⟩
  · refine law_of_read (readField_meas ρ) (shift_same h d) ?_ hX
    exact (field_ae hρ (shift_clocks h d)).trans (ae_of_all _ fun ω => field_shift hρ d)
  · refine law_of_read (readField_meas ρ) (cut_same h a).2 ?_ hX
    filter_upwards [search_event h] with ω e
    funext z w
    exact readField_elapsed hρ e.1 e.2 a
  · refine law_of_read (readField_meas ρ) (reflect_same h) ?_ hX
    exact (field_ae hρ (reflect_clocks h)).trans (ae_of_all _ fun ω => field_reflect hρ)
  · have hs := shift_clocks h (x+y)
    refine IdentDistrib.symm (law_of_read (pairRead_meas ρ w x y)
      ((reflect_same hs).trans (shift_same h (x+y))) ?_ ?_)
    · filter_upwards [search_event (reflect_clocks hs)] with ω e
      rw [pairRead_eq hρ e.1,pair_reflect,pair_shift]
      congr 1 <;> ring
    · filter_upwards [search_event h] with ω e
      exact pairRead_eq hρ e.1

/-! ### Independence of slabs -/

/-- A sequence is independent if each term is independent of all terms before it. -/
lemma sequence_indep {β : ℕ → Type*} [∀ k, MeasurableSpace (β k)] {f : ∀ k, Ω → β k}
    (h : ∀ k, IndepFun (fun ω (j : Fin k) => f j ω) (f k) P) : iIndepFun f P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert k S hk ih =>
    intro A hA
    have hkS : k ∉ S := fun hm => (hk k hm).false
    have hA' : ∀ i ∈ S, MeasurableSet (A i) := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    let B : Set (∀ j : Fin k, β j) := ⋂ j : Fin k, {g | (j : ℕ) ∈ S → g j ∈ A j}
    have hB : MeasurableSet B := MeasurableSet.iInter fun j => by
      by_cases hj : (j : ℕ) ∈ S
      · simp only [hj,true_imp_iff]
        exact measurable_pi_apply j (hA' _ hj)
      · simp [hj]
    have e : ⋂ i ∈ S, f i ⁻¹' A i = (fun ω (j : Fin k) => f j ω) ⁻¹' B := by
      ext ω
      simp only [mem_iInter,mem_preimage,B,mem_ofPred_eq]
      exact ⟨fun h j hj => h j hj,fun h i hi => h ⟨i,hk i hi⟩ hi⟩
    rw [Finset.set_biInter_insert,Finset.prod_insert hkS,← ih hA',inter_comm,e,
      (h k).measure_inter_preimage_eq_mul _ _ hB (hA k (Finset.mem_insert_self k S)),mul_comm]

lemma cutCounts_meas (a : Time) : Measurable (cutCounts a) := by
  unfold cutCounts
  fun_prop

lemma slab_cut {a e : Time} (hae : a ≤ e) :
    slabCounts a e n = cutCounts (e-a) (elapsed a n) := by
  funext i t
  simp only [slabCounts,elapsed,cutCounts]
  rw [← min_add_add_left,add_tsub_cancel_of_le hae]

lemma slab_slab {a e c : Time} (ha : a ≤ e) (h : e ≤ c) :
    slabCounts a e (cutCounts c n) = slabCounts a e n := by
  funext i t
  simp only [slabCounts,cutCounts,min_assoc,min_eq_left h,min_eq_left (ha.trans h)]

abbrev SlabWindow (a e : Time) := {w : Window // a ≤ w.val.1 ∧ w.val.2 ≤ e}

/-- The field of the windows of a slab, read from the counts of the slab. -/
def slabRead (ρ : ℝ) (a e : Time) (n : Counts) :
    Counts × (ℤ → SlabWindow a e → (ℤ → ℝ) × (EndFixed → ℝ → ℝ)) :=
  (n,fun z w => readField ρ n z
    ⟨(w.val.val.1-a,w.val.val.2-a),tsub_le_tsub_right w.val.property a⟩)

lemma slabRead_meas (ρ : ℝ) (a e : Time) : Measurable (slabRead ρ a e) :=
  measurable_id.prodMk (Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
    (readField_meas ρ).eval.eval)

lemma slabRead_eq (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (hd : exactDepth n) {a e : Time}
    (hae : a ≤ e) : slabRead ρ a e (slabCounts a e n) =
      (slabCounts a e n,fun z w => anchorField ρ n z w.val) := by
  refine Prod.ext rfl (funext fun z => funext fun w => ?_)
  have hw : a ≤ w.val.val.2 := w.property.1.trans w.val.property
  change readField ρ (slabCounts a e n) z _ = _
  rw [slab_cut hae,readField_cut (tsub_le_tsub_right w.property.2 a),
    readField_elapsed hρ hn hd]
  congr 1
  apply Subtype.ext
  exact Prod.ext (add_tsub_cancel_of_le w.property.1) (add_tsub_cancel_of_le hw)

theorem anchorRestart.{v} : AnchorRestart.{v} := by
  intro ρ hρ S _ P _ N h X
  have hρ := unit_mem hρ
  have ev := search_event h
  refine ⟨fun a => ?_,fun a ha => ?_⟩
  · intro past future
    obtain ⟨hi,hd⟩ := cut_same h a
    let f := fun n : Counts => (n,fun (z : ℤ) (w : {w : Window // w.val.2 ≤ a}) =>
      readField ρ n z w.val)
    let g := fun n : Counts => (n,readField ρ n)
    have hf : Measurable f := measurable_id.prodMk (Measurable.of_eval fun _ =>
      Measurable.of_eval fun _ => (readField_meas ρ).eval.eval)
    have hg : Measurable g := measurable_id.prodMk (readField_meas ρ)
    have ep : (f ∘ fun ω => cutCounts a (N ω)) =ᵐ[P] past := by
      filter_upwards [ev] with ω e
      refine Prod.ext rfl (funext fun z => funext fun w => ?_)
      exact (readField_cut w.property).trans (congrFun (congrFun (readField_eq hρ e.1 e.2) z) _)
    have ef : (g ∘ fun ω => elapsed a (N ω)) =ᵐ[P] future := by
      filter_upwards [ev] with ω e
      exact Prod.ext rfl (funext fun z => funext fun w => readField_elapsed hρ e.1 e.2 a)
    exact ⟨(hi.comp hf hg).congr ep ef,law_of_read hg hd ef
      (ev.mono fun ω e => Prod.ext rfl (readField_eq hρ e.1 e.2))⟩
  · have hc : iIndepFun (fun k ω => slabCounts (a k) (a (k+1)) (N ω)) P := by
      refine sequence_indep fun k => ?_
      have hk := (cut_same h (a k)).1
      have hm (c e : Time) : Measurable (slabCounts c e) := by
        unfold slabCounts
        fun_prop
      have := hk.comp (φ := fun n (j : Fin k) => slabCounts (a j) (a (j+1)) n)
        (ψ := cutCounts (a (k+1) - a k)) (Measurable.of_eval fun _ => hm _ _) (cutCounts_meas _)
      convert this using 1
      · funext ω j
        exact (slab_slab (ha (Nat.le_succ _)) (ha (Nat.succ_le_of_lt j.isLt))).symm
      · funext ω
        exact slab_cut (ha (Nat.le_succ k))
    refine (iIndepFun_congr fun k => ?_).mp
      (hc.comp (fun k => slabRead ρ (a k) (a (k+1))) fun k => slabRead_meas ρ _ _)
    filter_upwards [ev] with ω e
    exact slabRead_eq hρ e.1 e.2 (ha (Nat.le_succ k))

end TetrominoDeposition.Sh.Anchor

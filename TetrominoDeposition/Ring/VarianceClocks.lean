/-
Le Chen. Extend the clocks of a ring to clocks at all integers, on a larger space, for
P:ring-variance. Book, Chapter 1.
-/
module

public import TetrominoDeposition.Ring.VarianceTarget
public import TetrominoDeposition.Ring.CountLaw
public import TetrominoDeposition.Graphical.Inputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

/-- Take some coordinates from one space and the others from a second one. -/
lemma mix_indep {ι S T A : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace A]
    {P : Measure S} {Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (p : ι → Prop) [DecidablePred p] {f : ι → S → A} {g : ι → T → A}
    (hf : iIndepFun (fun i : {i // p i} => f i) P) (hg : iIndepFun g Q) :
    iIndepFun (fun i (ω : S × T) => if p i then f i ω.1 else g i ω.2) (P.prod Q) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf hg ⊢
  intro s B hB
  have e : (⋂ i ∈ s, (fun ω : S × T => if p i then f i ω.1 else g i ω.2) ⁻¹' B i) =
      (⋂ i ∈ s.subtype p, f i ⁻¹' B i) ×ˢ (⋂ i ∈ s.filter fun i => ¬p i, g i ⁻¹' B i) := by
    ext ω
    simp only [mem_iInter, mem_preimage, mem_prod, Finset.mem_subtype, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [i.2] using h i hi, fun i hi => by simpa [hi.2] using h i hi.1⟩
    · rintro ⟨h, h'⟩ i hi
      by_cases hp : p i
      · simpa [hp] using h ⟨i, hp⟩ hi
      · simpa [hp] using h' i ⟨hi, hp⟩
  rw [e, Measure.prod_prod, hf (s.subtype p) (sets := fun i => B i)
      (fun i hi => hB i (Finset.mem_subtype.mp hi)),
    hg (s.filter fun i => ¬p i) (fun i hi => hB i (Finset.mem_filter.mp hi).1),
    ← Finset.prod_filter_mul_prod_filter_not s p]
  congr 1
  · rw [← Finset.prod_subtype_eq_prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : (fun ω : S × T => if p i then f i ω.1 else g i ω.2) ⁻¹' B i =
        (f i ⁻¹' B i) ×ˢ univ := by ext ω; simp [i.2]
    rw [this, Measure.prod_prod, measure_univ, mul_one]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi := (Finset.mem_filter.mp hi).2
    have : (fun ω : S × T => if p i then f i ω.1 else g i ω.2) ⁻¹' B i =
        univ ×ˢ (g i ⁻¹' B i) := by ext ω; simp [hi]
    rw [this, Measure.prod_prod, measure_univ, one_mul]

variable {L : ℕ} [NeZero L]

/-- The clocks n at 0, ..., L-1 and the clocks r at all other integers. -/
def addClocks (n : SiteCounts L) (r : Counts) : Counts :=
  fun a => if 0 ≤ a ∧ a < L then n (a : ZMod L) else r a

lemma sites_addClocks (n : SiteCounts L) (r : Counts) : sites L (addClocks n r) = n := by
  funext i
  have hi : 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) < L :=
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt i)⟩
  have e : ((i.val : ℤ) : ZMod L) = i := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  change (if 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) < L then n ((i.val : ℤ) : ZMod L) else r i.val) = n i
  rw [ite_eq_left hi, e]

omit [NeZero L] in
lemma addClocks_meas : Measurable fun z : SiteCounts L × Counts => addClocks z.1 z.2 := by
  refine Measurable.of_eval fun a => ?_
  unfold addClocks
  by_cases h : 0 ≤ a ∧ a < L
  · simp only [h, and_self, ite_true]
    exact (measurable_pi_apply (a : ZMod L)).comp measurable_fst
  · simp only [h, ite_false]
    exact (measurable_pi_apply a).comp measurable_snd

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure S} {Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma pull_increments {X : S → Time → ℕ} (hm : Measurable X)
    (h : HasIndepIncrements (fun t ω => X ω t) P) {q : T → S} (hq : MeasurePreserving q Q P) :
    HasIndepIncrements (fun t ω => X (q ω) t) Q := by
  intro k t ht
  exact pull_indep hq (fun _ => hm.eval.sub hm.eval) (h k t ht)

omit [NeZero L] in
/-- Clocks at all integers whose restriction to the ring is N. -/
theorem clocks_added {N : S → SiteCounts L} {R : T → Counts} (hN : RingClocks P N)
    (hR : Clocks Q R) :
    Clocks (P.prod Q) fun ω : S × T => addClocks (N ω.1) (R ω.2) := by
  have h1 : MeasurePreserving Prod.fst (P.prod Q) P := measurePreserving_fst
  have h2 : MeasurePreserving Prod.snd (P.prod Q) Q := measurePreserving_snd
  have hin {a : ℤ} (h : 0 ≤ a ∧ a < L) (ω : S × T) :
      addClocks (N ω.1) (R ω.2) a = N ω.1 (a : ZMod L) := ite_eq_left h
  have hout {a : ℤ} (h : ¬(0 ≤ a ∧ a < L)) (ω : S × T) :
      addClocks (N ω.1) (R ω.2) a = R ω.2 a := ite_eq_right h
  refine ⟨addClocks_meas.comp ((hN.1.comp measurable_fst).prodMk (hR.1.comp measurable_snd)),
    ?_, ?_, fun a => ?_, fun a s t hst => ?_⟩
  · filter_upwards [h1.quasiMeasurePreserving.ae hN.2.1, h2.quasiMeasurePreserving.ae hR.2.1]
      with ω hn hr a
    by_cases h : 0 ≤ a ∧ a < L
    · rw [hin h]; exact hn _
    · rw [hout h]; exact hr _
  · refine mix_indep (fun a : ℤ => 0 ≤ a ∧ a < L) (f := fun a ω => N ω (a : ZMod L))
      (g := fun a ω => R ω a) ?_ hR.2.2.1
    refine hN.2.2.1.precomp (g := fun a : {a : ℤ // 0 ≤ a ∧ a < L} => (a.1 : ZMod L)) ?_
    intro a b hab
    have := (ZMod.intCast_eq_intCast_iff' _ _ _).mp hab
    rw [Int.emod_eq_of_lt a.2.1 a.2.2, Int.emod_eq_of_lt b.2.1 b.2.2] at this
    exact Subtype.ext this
  · by_cases h : 0 ≤ a ∧ a < L
    · simp_rw [hin h]; exact pull_increments hN.1.eval (hN.2.2.2.1 _) h1
    · simp_rw [hout h]; exact pull_increments hR.1.eval (hR.2.2.2.1 a) h2
  · by_cases h : 0 ≤ a ∧ a < L
    · simp_rw [hin h]; exact (hN.2.2.2.2 _ s t hst).comp h1.hasLaw
    · simp_rw [hout h]; exact (hR.2.2.2.2 a s t hst).comp h2.hasLaw

lemma pull_clocks {R : S → Counts} (h : Clocks P R) {q : T → S} (hq : MeasurePreserving q Q P) :
    Clocks Q (R ∘ q) :=
  ⟨h.1.comp hq.measurable, hq.quasiMeasurePreserving.ae h.2.1,
    pull_indep hq (fun _ => h.1.eval) h.2.2.1,
    fun a => pull_increments h.1.eval (h.2.2.2.1 a) hq,
    fun a s t hst => (h.2.2.2.2 a s t hst).comp hq.hasLaw⟩

end TetrominoDeposition.Ring

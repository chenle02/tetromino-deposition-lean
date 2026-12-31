/-
Le Chen. The exterior model (row 4, unit 4D2): on two independent copies, the record with the
exterior lines of the first copy and the other lines of the second copy is again a marked line
record with sticky fraction α. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ExteriorModel.Target
public import TetrominoDeposition.Ring.TwoChances.Indep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Exterior TwoChances

namespace ExteriorModel

/-! ### Mixing the coordinates of two copies -/

section Mix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

open scoped Classical in
/-- Coordinates in S read from the first copy, the others from the second. -/
def mix {ι : Type*} {β : ι → Type*} (S : Set ι) (f : ∀ i, Ω → β i) : ∀ i, Ω × Ω → β i :=
  fun i q => if i ∈ S then f i q.1 else f i q.2

omit [MeasurableSpace Ω] in
lemma mix_in {ι : Type*} {β : ι → Type*} {S : Set ι} (f : ∀ i, Ω → β i) {i : ι} (h : i ∈ S)
    (q : Ω × Ω) : mix S f i q = f i q.1 := by
  classical
  simp [mix, h]

omit [MeasurableSpace Ω] in
lemma mix_out {ι : Type*} {β : ι → Type*} {S : Set ι} (f : ∀ i, Ω → β i) {i : ι} (h : i ∉ S)
    (q : Ω × Ω) : mix S f i q = f i q.2 := by
  classical
  simp [mix, h]

/-- Independent coordinates stay independent when each is read from one of
two independent copies. -/
lemma mix_iIndepFun {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {f : ∀ i, Ω → β i} (hf : iIndepFun f P) (S : Set ι) :
    iIndepFun (mix S f) (P.prod P) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro T sets hs
  have hset : (⋂ i ∈ T, mix S f i ⁻¹' sets i) =
      (⋂ i ∈ T.filter (· ∈ S), f i ⁻¹' sets i) ×ˢ
        (⋂ i ∈ T.filter (fun i => i ∉ S), f i ⁻¹' sets i) := by
    ext q
    simp only [mem_iInter, mem_preimage, mem_prod, Finset.mem_filter]
    constructor
    · intro h
      refine ⟨fun i ⟨hi, hS⟩ => ?_, fun i ⟨hi, hS⟩ => ?_⟩
      · have := h i hi; rwa [mix_in f hS] at this
      · have := h i hi; rwa [mix_out f hS] at this
    · rintro ⟨h1, h2⟩ i hi
      by_cases hS : i ∈ S
      · rw [mix_in f hS]; exact h1 i ⟨hi, hS⟩
      · rw [mix_out f hS]; exact h2 i ⟨hi, hS⟩
  have hone : ∀ i, (P.prod P) (mix S f i ⁻¹' sets i) = P (f i ⁻¹' sets i) := by
    intro i
    by_cases hS : i ∈ S
    · have e : mix S f i ⁻¹' sets i = (f i ⁻¹' sets i) ×ˢ univ := by
        ext q; simp [mix_in f hS]
      rw [e, Measure.prod_prod, measure_univ, mul_one]
    · have e : mix S f i ⁻¹' sets i = univ ×ˢ (f i ⁻¹' sets i) := by
        ext q; simp [mix_out f hS]
      rw [e, Measure.prod_prod, measure_univ, one_mul]
  rw [hset, Measure.prod_prod, hf _ (fun i hi => hs i (Finset.mem_filter.mp hi).1),
    hf _ (fun i hi => hs i (Finset.mem_filter.mp hi).1),
    ← Finset.prod_filter_mul_prod_filter_not T (· ∈ S)]
  simp only [hone]

lemma iIndepFun_fst {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {f : ∀ i, Ω → β i} (hf : iIndepFun f P) :
    iIndepFun (fun i (q : Ω × Ω) => f i q.1) (P.prod P) := by
  have h := mix_iIndepFun hf univ
  have e : mix univ f = fun i (q : Ω × Ω) => f i q.1 := by
    funext i q; exact mix_in f (mem_univ i) q
  rwa [e] at h

lemma iIndepFun_snd {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {f : ∀ i, Ω → β i} (hf : iIndepFun f P) :
    iIndepFun (fun i (q : Ω × Ω) => f i q.2) (P.prod P) := by
  have h := mix_iIndepFun hf ∅
  have e : mix ∅ f = fun i (q : Ω × Ω) => f i q.2 := by
    funext i q; exact mix_out f (notMem_empty i) q
  rwa [e] at h

lemma incr_fst {X : Time → Ω → ℕ} (h : HasIndepIncrements X P) :
    HasIndepIncrements (fun t (q : Ω × Ω) => X t q.1) (P.prod P) :=
  fun n t ht => iIndepFun_fst (h n t ht)

lemma incr_snd {X : Time → Ω → ℕ} (h : HasIndepIncrements X P) :
    HasIndepIncrements (fun t (q : Ω × Ω) => X t q.2) (P.prod P) :=
  fun n t ht => iIndepFun_snd (h n t ht)

end Mix

/-! ### The merged record of two copies -/

lemma meas_of_eval' {δ ι β : Type*} [MeasurableSpace β] [MeasurableSpace δ] {g : δ → ι → β}
    (h : ∀ i, Measurable fun x => g x i) : Measurable g :=
  measurable_pi_iff.mpr h

section Merged

variable {α : unitInterval} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Counts} {K : Ω → Cell.Bits}

/-- Lines and bits as random variables of one type. -/
def jointRV (N : Ω → Counts) (K : Ω → Cell.Bits) : ℤ ⊕ (ℤ × ℕ) → Ω → (Time → ℕ) × Bool
  | Sum.inl i => fun ω => (N ω i, false)
  | Sum.inr p => fun ω => (fun _ => 0, K ω p)

omit [IsProbabilityMeasure P] in
lemma jointRV_iIndep (hm : MarkedClocks α P N K) : iIndepFun (jointRV N K) P := by
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le (joint_iIndep hm) fun j => ?_
  cases j with
  | inl i =>
    change MeasurableSpace.comap ((fun x : Time → ℕ => (x, false)) ∘ fun ω => N ω i) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_id.prodMk measurable_const).comap_le
  | inr p =>
    change MeasurableSpace.comap ((fun x : Bool => ((fun _ => 0 : Time → ℕ), x)) ∘
      fun ω => K ω p) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_const.prodMk measurable_id).comap_le

omit [IsProbabilityMeasure P] in
lemma jointRV_meas (hm : MarkedClocks α P N K) (j : ℤ ⊕ (ℤ × ℕ)) : Measurable (jointRV N K j) := by
  cases j with
  | inl i => exact (hm.1.1.eval).prodMk measurable_const
  | inr p => exact measurable_const.prodMk hm.2.1.eval

omit mΩ in
lemma merge_line (L : ℕ) (N : Ω → Counts) (K : Ω → Cell.Bits) (i : ℤ) (q : Ω × Ω) :
    mergeCounts L (N q.1) (N q.2) i = (mix (lineSet (exterior L)) (jointRV N K) (Sum.inl i) q).1 := by
  by_cases h : i ∈ exterior L
  · rw [mix_in _ (show Sum.inl i ∈ lineSet (exterior L) from h)]
    simp [mergeCounts, h, jointRV]
  · rw [mix_out _ (show Sum.inl i ∉ lineSet (exterior L) from h)]
    simp [mergeCounts, h, jointRV]

omit mΩ in
lemma merge_bit (L : ℕ) (N : Ω → Counts) (K : Ω → Cell.Bits) (p : ℤ × ℕ) (q : Ω × Ω) :
    mergeBits L (K q.1) (K q.2) p = (mix (lineSet (exterior L)) (jointRV N K) (Sum.inr p) q).2 := by
  by_cases h : p.1 ∈ exterior L
  · rw [mix_in _ (show Sum.inr p ∈ lineSet (exterior L) from h)]
    simp [mergeBits, h, jointRV]
  · rw [mix_out _ (show Sum.inr p ∉ lineSet (exterior L) from h)]
    simp [mergeBits, h, jointRV]

omit mΩ in
lemma merge_line_fst (L : ℕ) {i : ℤ} (h : i ∈ exterior L) :
    (fun q : Ω × Ω => mergeCounts L (N q.1) (N q.2) i) = fun q => N q.1 i := by
  funext q; simp [mergeCounts, h]

omit mΩ in
lemma merge_line_snd (L : ℕ) {i : ℤ} (h : i ∉ exterior L) :
    (fun q : Ω × Ω => mergeCounts L (N q.1) (N q.2) i) = fun q => N q.2 i := by
  funext q; simp [mergeCounts, h]

/-- The merged record of two independent copies is a marked line record. -/
theorem merged_clocks (hm : MarkedClocks α P N K) (L : ℕ) :
    MarkedClocks α (P.prod P) (fun q => mergeCounts L (N q.1) (N q.2))
      (fun q => mergeBits L (K q.1) (K q.2)) := by
  classical
  set Z := mix (lineSet (exterior L)) (jointRV N K)
  have hZ : iIndepFun Z (P.prod P) := mix_iIndepFun (jointRV_iIndep hm) _
  have hZm : ∀ j, Measurable (Z j) := by
    intro j
    by_cases h : j ∈ lineSet (exterior L)
    · have e : Z j = fun q => jointRV N K j q.1 := funext fun q => mix_in _ h q
      rw [e]; exact (jointRV_meas hm j).comp measurable_fst
    · have e : Z j = fun q => jointRV N K j q.2 := funext fun q => mix_out _ h q
      rw [e]; exact (jointRV_meas hm j).comp measurable_snd
  have hN : Measurable fun q : Ω × Ω => mergeCounts L (N q.1) (N q.2) := by
    refine Measurable.of_eval fun i => ?_
    have e : (fun q : Ω × Ω => mergeCounts L (N q.1) (N q.2) i) = fun q => (Z (Sum.inl i) q).1 :=
      funext fun q => merge_line L N K i q
    rw [e]; exact measurable_fst.comp (hZm _)
  have hK : Measurable fun q : Ω × Ω => mergeBits L (K q.1) (K q.2) := by
    refine Measurable.of_eval fun p => ?_
    have e : (fun q : Ω × Ω => mergeBits L (K q.1) (K q.2) p) = fun q => (Z (Sum.inr p) q).2 :=
      funext fun q => merge_bit L N K p q
    rw [e]; exact measurable_snd.comp (hZm _)
  refine ⟨⟨hN, ?_, ?_, ?_, ?_⟩, hK, ?_, ?_, ?_⟩
  · -- paths
    have h1 := (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae hm.1.2.1
    have h2 := (measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae hm.1.2.1
    filter_upwards [h1, h2] with q hq1 hq2 i
    by_cases h : i ∈ exterior L
    · simp only [mergeCounts, h, ↓reduceIte]; exact hq1 i
    · simp only [mergeCounts, h, ↓reduceIte]; exact hq2 i
  · -- independent lines
    have h := (hZ.comp (fun _ => Prod.fst) (fun _ => measurable_fst)).precomp Sum.inl_injective
    convert h using 1
    funext i q
    exact merge_line L N K i q
  · -- independent increments
    intro i
    by_cases h : i ∈ exterior L
    · have e : (fun t (q : Ω × Ω) => mergeCounts L (N q.1) (N q.2) i t) =
          fun t q => N q.1 i t := by funext t q; simp [mergeCounts, h]
      rw [e]; exact incr_fst (hm.1.2.2.2.1 i)
    · have e : (fun t (q : Ω × Ω) => mergeCounts L (N q.1) (N q.2) i t) =
          fun t q => N q.2 i t := by funext t q; simp [mergeCounts, h]
      rw [e]; exact incr_snd (hm.1.2.2.2.1 i)
  · -- Poisson increments
    intro i s t hst
    by_cases h : i ∈ exterior L
    · have e : (fun q : Ω × Ω => mergeCounts L (N q.1) (N q.2) i t -
          mergeCounts L (N q.1) (N q.2) i s) =
          (fun ω => N ω i t - N ω i s) ∘ Prod.fst := by funext q; simp [mergeCounts, h]
      rw [e]; exact (hm.1.2.2.2.2 i s t hst).comp measurePreserving_fst.hasLaw
    · have e : (fun q : Ω × Ω => mergeCounts L (N q.1) (N q.2) i t -
          mergeCounts L (N q.1) (N q.2) i s) =
          (fun ω => N ω i t - N ω i s) ∘ Prod.snd := by funext q; simp [mergeCounts, h]
      rw [e]; exact (hm.1.2.2.2.2 i s t hst).comp measurePreserving_snd.hasLaw
  · -- lines independent of bits
    rw [IndepFun_iff_Indep]
    have hle : ∀ j, MeasurableSpace.comap (Z j) inferInstance ≤ (inferInstance : MeasurableSpace (Ω × Ω)) :=
      fun j => (hZm j).comap_le
    have hI := indep_iSup_of_disjoint hle ((iIndepFun_iff_iIndep _ _ _).mp hZ)
      (S := range Sum.inl) (T := range Sum.inr) (by
        rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨p, hp⟩; cases hp)
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hI ?_) ?_
    · have hNm : Measurable[⨆ j ∈ range Sum.inl, MeasurableSpace.comap (Z j) inferInstance]
          (fun q : Ω × Ω => mergeCounts L (N q.1) (N q.2)) := by
        refine @meas_of_eval' _ _ _ _ (⨆ j ∈ range Sum.inl, MeasurableSpace.comap (Z j) inferInstance)
          _ fun i => ?_
        have e : (fun q : Ω × Ω => mergeCounts L (N q.1) (N q.2) i) = fun q => (Z (Sum.inl i) q).1 :=
          funext fun q => merge_line L N K i q
        rw [e]
        exact measurable_fst.comp ((comap_measurable (Z (Sum.inl i))).mono
          (le_iSup₂ (f := fun j (_ : j ∈ range Sum.inl) => MeasurableSpace.comap (Z j) inferInstance)
            (Sum.inl i) ⟨i, rfl⟩) le_rfl)
      exact hNm.comap_le
    · have hKm : Measurable[⨆ j ∈ range Sum.inr, MeasurableSpace.comap (Z j) inferInstance]
          (fun q : Ω × Ω => mergeBits L (K q.1) (K q.2)) := by
        refine @meas_of_eval' _ _ _ _ (⨆ j ∈ range Sum.inr, MeasurableSpace.comap (Z j) inferInstance)
          _ fun p => ?_
        have e : (fun q : Ω × Ω => mergeBits L (K q.1) (K q.2) p) = fun q => (Z (Sum.inr p) q).2 :=
          funext fun q => merge_bit L N K p q
        rw [e]
        exact measurable_snd.comp ((comap_measurable (Z (Sum.inr p))).mono
          (le_iSup₂ (f := fun j (_ : j ∈ range Sum.inr) => MeasurableSpace.comap (Z j) inferInstance)
            (Sum.inr p) ⟨p, rfl⟩) le_rfl)
      exact hKm.comap_le
  · -- independent bits
    have h := (hZ.comp (fun _ => Prod.snd) (fun _ => measurable_snd)).precomp Sum.inr_injective
    convert h using 1
    funext p q
    exact merge_bit L N K p q
  · -- Bernoulli bits
    intro p
    by_cases h : p.1 ∈ exterior L
    · have e : (fun q : Ω × Ω => mergeBits L (K q.1) (K q.2) p) = (fun ω => K ω p) ∘ Prod.fst := by
        funext q; simp [mergeBits, h]
      rw [e]; exact (hm.2.2.2.2 p).comp measurePreserving_fst.hasLaw
    · have e : (fun q : Ω × Ω => mergeBits L (K q.1) (K q.2) p) = (fun ω => K ω p) ∘ Prod.snd := by
        funext q; simp [mergeBits, h]
      rw [e]; exact (hm.2.2.2.2 p).comp measurePreserving_snd.hasLaw

end Merged

/-- The field of the merged record is the merged field (plain, line by line). -/
lemma fieldOf_merge (L : ℕ) (n₁ n₂ : Counts) (k₁ k₂ : Cell.Bits) :
    Cell.fieldOf (mergeCounts L n₁ n₂) (mergeBits L k₁ k₂) =
      merge L (Cell.fieldOf n₁ k₁) (Cell.fieldOf n₂ k₂) := by
  funext p t
  unfold Cell.fieldOf Cell.stream Cell.splitAt merge
  by_cases h : p.1 ∈ exterior L
  · simp [mergeCounts, mergeBits, h]
  · simp [mergeCounts, mergeBits, h]

end ExteriorModel

end TetrominoDeposition.Ring

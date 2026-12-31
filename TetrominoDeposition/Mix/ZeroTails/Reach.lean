/-
Le Chen. Proof of `ZeroTails`, step 5: paths between two sites as events. The event that a path from
y to x over (a,t] has noise above c is read from the past at t and from the future at a. Paths are
cut and joined, and a stop is followed by an independent past.
-/
module

public import TetrominoDeposition.Mix.ZeroTails.Window

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroTails

open Graphical

/-- There is a path from the output y at age t to the site x at the cut a with noise q. -/
def Hop (n : Counts) (w : Noise) (a t : Time) (y x : ℤ) (q : ℝ) : Prop :=
  ∃ l, NoiseRoute 0 n w a true t y l x q

variable {n : Counts} {w : Noise} {a s t : Time} {x y z : ℤ} {q q' : ℝ}

lemma hop_mem : Hop n w a t y x q ↔ ∃ p ∈ noiseRoutes 0 n w a t y, p.2.1 = x ∧ p.2.2 = q := by
  constructor
  · rintro ⟨l,h⟩
    exact ⟨(l,x,q),h,rfl,rfl⟩
  · rintro ⟨p,h,rfl,rfl⟩
    exact ⟨p.1,h⟩

/-- Paths join at a cut. -/
lemma Hop.join (h : Hop n w s t y z q) (h' : Hop n w a s z x q') (has : a ≤ s) (hst : s ≤ t) :
    Hop n w a t y x (q + q') := by
  obtain ⟨l,h⟩ := h
  obtain ⟨l',h'⟩ := h'
  exact ⟨_,h.join (show before true s t from hst) has h'⟩

/-- Every path can be cut at every age. -/
theorem route_split {r : ℝ} (has : a ≤ s) {e : Bool} {t : Time} {x y : ℤ} {cs : List ℤ} {q : ℝ}
    (h : NoiseRoute r n w a e t x cs y q) (hs : (e = true ∧ s ≤ t) ∨ s < t) :
    ∃ (later earlier : List ℤ) (z : ℤ) (q₁ q₂ : ℝ), NoiseRoute r n w s e t x later z q₁ ∧
      NoiseRoute r n w a true s z earlier y q₂ ∧ cs = later ++ earlier ∧ q = q₁ + q₂ := by
  have up {e : Bool} {t v : Time} (hv : v ∈ window e s t) : v ∈ window e a t := by
    cases e
    · exact ⟨has.trans_lt hv.1,hv.2⟩
    · exact ⟨has.trans_lt hv.1,hv.2⟩
  have low {e : Bool} {t v : Time} (hv : v ∈ window e s t) : s < v := by
    cases e
    · exact hv.1
    · exact hv.1
  have down {e : Bool} {t v : Time} (ht : (e = true ∧ s ≤ t) ∨ s < t)
      (hv : v ∈ window true a s) : v ∈ window e a t := by
    have hv' : a < v ∧ v ≤ s := hv
    cases e
    · rcases ht with ⟨h,_⟩ | h
      · cases h
      · exact ⟨hv'.1,hv'.2.trans_lt h⟩
    · exact ⟨hv'.1,hv'.2.trans (ht.elim (·.2) le_of_lt)⟩
  induction h with
  | @stop e t x none =>
    refine ⟨[],[],x,_,_,.stop fun v hv => none v (up hv),.stop fun v hv => none v (down hs hv),
      rfl,?_⟩
    simp [topValue]
  | @step e t x u c rest y q hu hit last hc tail ih =>
    rcases lt_or_ge s u with hsu | hus
    · obtain ⟨l,m,z,q₁,q₂,h₁,h₂,h₃,h₄⟩ := ih (.inr hsu)
      have hu' : u ∈ window e s t := by
        cases e
        · exact ⟨hsu,hu.2⟩
        · exact ⟨hsu,hu.2⟩
      refine ⟨c :: l,m,z,_,q₂,.step hu' hit (fun v hv => last v (up hv)) hc h₁,h₂,
        by rw [h₃]; rfl,?_⟩
      rw [h₄]
      ring
    · have hau : a < u := by
        cases e
        · exact hu.1
        · exact hu.1
      refine ⟨[],c :: rest,x,_,_,.stop fun v hv hr => ?_,
        .step (show u ∈ window true a s from ⟨hau,hus⟩) hit (fun v hv => last v (down hs hv)) hc
          tail,rfl,?_⟩
      · exact absurd ((last v (up hv) hr).trans hus) (not_le.mpr (low hv))
      · simp only [topValue,ite_true]
        ring

lemma Hop.split (h : Hop n w a t y x q) (has : a ≤ s) (hst : s ≤ t) :
    ∃ z q₁ q₂, Hop n w s t y z q₁ ∧ Hop n w a s z x q₂ ∧ q = q₁ + q₂ := by
  obtain ⟨l,h⟩ := h
  obtain ⟨l₁,l₂,z,q₁,q₂,h₁,h₂,-,e⟩ := route_split has h (.inl ⟨rfl,hst⟩)
  exact ⟨z,q₁,q₂,⟨l₁,h₁⟩,⟨l₂,h₂⟩,e⟩

lemma hop_stay (hn : regular n) (w : Noise) (a t : Time) (x : ℤ) : ∃ q, Hop n w a t x x q := by
  obtain ⟨m,q,h⟩ := stay_path hn w a x true t
  exact ⟨q,_,h⟩

/-- Over an empty window the path is at its output and has no noise. -/
lemma hop_self (h : Hop n w t t y x q) : x = y ∧ q = 0 := by
  obtain ⟨l,h⟩ := h
  cases h with
  | stop _ => exact ⟨rfl,by simp [topValue]⟩
  | step hu => exact (lt_irrefl _ (hu.1.trans_le hu.2)).elim

section Event

variable {Ω : Type*} {N : Ω → Counts} {W : Ω → Noise}

/-- A profile with one high site. -/
def spike (x : ℤ) (K : ℕ) : Profile ℝ := fun i => if i = x then (K : ℝ) else 0

/-- The event that a path from y to x over (a,t] has noise above c, read from the process. -/
def reach (N : Ω → Counts) (W : Ω → Noise) (a t : Time) (y x : ℤ) (c : ℝ) : Set Ω :=
  ⋃ K₀ : ℕ, ⋂ K : ℕ, ⋂ _ : K₀ ≤ K, {ω | c + K < read N W (spike x K) y a t ω}

theorem reach_iff {ω : Ω} (hn : good (N ω)) (hw : ∀ i, IsCadlag (W ω i)) (hat : a ≤ t) {c : ℝ} :
    ω ∈ reach N W a t y x c ↔ ∃ q, c < q ∧ Hop (N ω) (W ω) a t y x q := by
  simp only [reach, mem_iUnion, mem_iInter, mem_ofPred_eq, read_eq hn hw _ y hat]
  have top (K : ℕ) := (best_greatest hn (W ω) (spike x K) y a t).2
  constructor
  · rintro ⟨K₀,h⟩
    obtain ⟨M,hM⟩ := ((best_greatest hn (W ω) 0 y a t).1.image fun p => p.2.2).bddAbove
    obtain ⟨K,hK⟩ := exists_nat_gt (max (K₀ : ℝ) (M - c))
    have h₁ := h K (by exact_mod_cast ((le_max_left _ _).trans hK.le))
    obtain ⟨p,hp,e⟩ := (top K).1
    dsimp only at e
    rw [← e] at h₁
    have h₂ : p.2.2 ≤ M := hM (mem_image_of_mem _ hp)
    by_cases hx : p.2.1 = x
    · refine ⟨p.2.2,?_,hop_mem.mpr ⟨p,hp,hx,rfl⟩⟩
      rw [spike, ite_eq_left hx] at h₁
      linarith
    · rw [spike, ite_eq_right hx] at h₁
      linarith [le_max_right (K₀ : ℝ) (M - c)]
  · rintro ⟨q,hq,h⟩
    obtain ⟨p,hp,hx,rfl⟩ := hop_mem.mp h
    refine ⟨0,fun K _ => ?_⟩
    have := (top K).2 (mem_image_of_mem _ hp)
    rw [spike, ite_eq_left hx] at this
    linarith

lemma reach_future (a t : Time) (y x : ℤ) (c : ℝ) :
    MeasurableSet[Future N W a] (reach N W a t y x c) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    @measurableSet_lt ℝ Ω _ _ _ (Future N W a) _ _ _ _ _ measurable_const (read_future _ y a t)

lemma reach_past (hat : a ≤ t) (hts : t ≤ s) (y x : ℤ) (c : ℝ) :
    MeasurableSet[Past N W s] (reach N W a t y x c) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    @measurableSet_lt ℝ Ω _ _ _ (Past N W s) _ _ _ _ _ measurable_const (read_past _ y hat hts)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma future_past (h : StickyNoise P N W) (s : Time) {A B : Set Ω}
    (hA : MeasurableSet[Future N W s] A) (hB : MeasurableSet[Past N W s] B) :
    P (A ∩ B) = P A * P B := by
  have := (field_indep h s).symm
  rw [IndepFun_iff] at this
  exact this A B hA hB

/-- The event A of the future is covered by countably many events R of the future. After
R i the event B i of the past has probability at most ε. -/
theorem restart_split {ι : Type*} [Countable ι] (h : StickyNoise P N W) (s : Time) {A : Set Ω}
    {R B : ι → Set Ω} {ε : ℝ≥0∞} (hA : MeasurableSet[Future N W s] A)
    (hR : ∀ i, MeasurableSet[Future N W s] (R i)) (hB : ∀ i, MeasurableSet[Past N W s] (B i))
    (hε : ∀ i, P (B i) ≤ ε) :
    ∃ D : ι → Set Ω, (∀ i, D i ⊆ R i) ∧ (⋃ i, D i) = ⋃ i, R i ∧
      P (⋃ i, A ∩ D i ∩ B i) ≤ ε * P A := by
  classical
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat ι
  let D (i : ι) : Set Ω := R i \ ⋃ j, ⋃ _ : f j < f i, R j
  have hD (i : ι) : MeasurableSet[Future N W s] (D i) :=
    (hR i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hR j)
  have dis : Pairwise (Disjoint on fun i => A ∩ D i) := by
    intro i j hij
    refine disjoint_left.mpr fun ω h₁ h₂ => ?_
    rcases lt_trichotomy (f i) (f j) with k | k | k
    · exact h₂.2.2 (mem_iUnion₂.mpr ⟨i,k,h₁.2.1⟩)
    · exact hij (hf k)
    · exact h₁.2.2 (mem_iUnion₂.mpr ⟨j,k,h₂.2.1⟩)
  refine ⟨D,fun i => sdiff_subset,subset_antisymm (iUnion_mono fun i => sdiff_subset) ?_,?_⟩
  · intro ω hω
    have ne : ∃ m, ∃ i, f i = m ∧ ω ∈ R i := by
      obtain ⟨i,hi⟩ := mem_iUnion.mp hω
      exact ⟨_,i,rfl,hi⟩
    obtain ⟨i,hi,hr⟩ := Nat.find_spec ne
    refine mem_iUnion.mpr ⟨i,hr,fun k => ?_⟩
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp k
    exact Nat.find_min ne (hi ▸ hj) ⟨j,rfl,hj'⟩
  · calc _ ≤ ∑' i, P (A ∩ D i ∩ B i) := measure_iUnion_le _
      _ ≤ ∑' i, ε * P (A ∩ D i) := by
        refine tsum_le_tsum fun i => ?_
        rw [future_past h s (hA.inter (hD i)) (hB i), mul_comm]
        exact mul_le_mul_left (hε i) _
      _ = ε * P (⋃ i, A ∩ D i) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion dis fun i => future_le h s _ (hA.inter (hD i))]
      _ ≤ _ := mul_le_mul_right (measure_mono (iUnion_subset fun i => inter_subset_left)) _

/-- **Restart, upper form.** If U forces the event B i after every R i, then A ∩ U has at most
the part ε of the probability of A. -/
theorem restart_le {ι : Type*} [Countable ι] (h : StickyNoise P N W) (s : Time) {A U : Set Ω}
    {R B : ι → Set Ω} {ε : ℝ≥0∞} (hA : MeasurableSet[Future N W s] A)
    (hR : ∀ i, MeasurableSet[Future N W s] (R i)) (hB : ∀ i, MeasurableSet[Past N W s] (B i))
    (hε : ∀ i, P (B i) ≤ ε) (cover : ∀ᵐ ω ∂P, ω ∈ A → ω ∈ U → ∃ i, ω ∈ R i)
    (force : ∀ᵐ ω ∂P, ω ∈ A → ω ∈ U → ∀ i, ω ∈ R i → ω ∈ B i) : P (A ∩ U) ≤ ε * P A := by
  obtain ⟨D,hD,hU,hP⟩ := restart_split h s hA hR hB hε
  refine le_trans (measure_mono_ae ?_) hP
  filter_upwards [cover,force] with ω c f hω
  have : ω ∈ ⋃ i, D i := hU ▸ mem_iUnion.mpr (c hω.1 hω.2)
  obtain ⟨i,hi⟩ := mem_iUnion.mp this
  exact mem_iUnion.mpr ⟨i,⟨hω.1,hi⟩,f hω.1 hω.2 i (hD i hi)⟩

/-- **Restart at a stop.** The events A k are disjoint, each in the future of its age s k. After
every R k i the target T holds unless B k i does. Then the union of the A k has probability at most
2 P(T), if each B k i has probability at most 1/2. -/
theorem stop_le {ι : Type*} [Countable ι] (h : StickyNoise P N W) (s : ℕ → Time) (K : Finset ℕ)
    {A : ℕ → Set Ω} {T : Set Ω} {R B : ℕ → ι → Set Ω}
    (hA : ∀ k ∈ K, MeasurableSet[Future N W (s k)] (A k))
    (dis : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → Disjoint (A k) (A l))
    (hR : ∀ k ∈ K, ∀ i, MeasurableSet[Future N W (s k)] (R k i))
    (hB : ∀ k ∈ K, ∀ i, MeasurableSet[Past N W (s k)] (B k i))
    (half : ∀ k ∈ K, ∀ i, P (B k i) ≤ 1 / 2)
    (cover : ∀ᵐ ω ∂P, ∀ k ∈ K, ω ∈ A k → ω ∉ T → ∃ i, ω ∈ R k i)
    (force : ∀ᵐ ω ∂P, ∀ k ∈ K, ω ∈ A k → ω ∉ T → ∀ i, ω ∈ R k i → ω ∈ B k i) :
    ∑ k ∈ K, P (A k) ≤ 2 * P T := by
  have hM (k) (hk : k ∈ K) : MeasurableSet (A k) := future_le h (s k) _ (hA k hk)
  have one (k) (hk : k ∈ K) : P (A k) ≤ 1 / 2 * P (A k) + P (A k ∩ T) := by
    have := restart_le h (s k) (U := Tᶜ) (hA k hk) (hR k hk) (hB k hk) (half k hk)
      (cover.mono fun ω c a u => c k hk a u) (force.mono fun ω c a u => c k hk a u)
    calc P (A k) ≤ P (A k ∩ Tᶜ) + P (A k ∩ T) := by
          refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
          by_cases ht : ω ∈ T
          · exact .inr ⟨hω,ht⟩
          · exact .inl ⟨hω,ht⟩
      _ ≤ _ := add_le_add_left this _
  have half_le (k) (hk : k ∈ K) : P (A k) ≤ 2 * P (A k ∩ T) := by
    have f1 := measure_ne_top P (A k)
    have f2 := measure_ne_top P (A k ∩ T)
    have := ENNReal.toReal_mono (by finiteness) (one k hk)
    rw [ENNReal.toReal_add (by finiteness) f2, ENNReal.toReal_mul] at this
    rw [← ENNReal.toReal_le_toReal f1 (by finiteness), ENNReal.toReal_mul]
    norm_num at this ⊢
    linarith
  calc _ ≤ ∑ k ∈ K, 2 * P (A k ∩ T) := Finset.sum_le_sum half_le
    _ = 2 * P.restrict T (⋃ k ∈ K, A k) := by
      rw [← Finset.mul_sum, measure_biUnion_finset (fun k hk l hl hkl => dis k hk l hl hkl) hM]
      congr 1
      exact Finset.sum_congr rfl fun k hk => (Measure.restrict_apply (hM k hk)).symm
    _ ≤ 2 * P T := by
      refine mul_le_mul_right ((measure_mono (subset_univ _)).trans ?_) _
      rw [Measure.restrict_apply_univ]

end Event

end TetrominoDeposition.Mix.ZeroTails

/- Le Chen. I2, L:sh-i2. Adapted from Sh/Rays/Tails/Reach for move reward 3/4. -/
module

public import TetrominoDeposition.Sh.UprightEquilibrium.Rays.Tails.Window
public import TetrominoDeposition.Sh.UprightEquilibrium.Types

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Equilibrium.Rays.Tail

open Graphical Cell

open Anchor

def Hop (n : Counts) (a t : Time) (y x : ℤ) (q : ℝ) : Prop :=
  ∃ l, moves (3/4) n full a y (Ioc a t) l x q

variable {n : Counts} {a s t : Time} {x y z : ℤ} {q q' : ℝ}

lemma Hop.join (h : Hop n s t y z q) (h' : Hop n a s z x q') (has : a ≤ s) (hst : s ≤ t) :
    Hop n a t y x (q + q') := by
  obtain ⟨l,h⟩ := h
  obtain ⟨l',h'⟩ := h'
  exact ⟨_,(split_moves has hst).mpr ⟨_,_,_,_,_,h,h',rfl,add_comm ..⟩⟩

lemma Hop.split (h : Hop n a t y x q) (has : a ≤ s) (hst : s ≤ t) :
    ∃ z q₁ q₂, Hop n s t y z q₁ ∧ Hop n a s z x q₂ ∧ q = q₁ + q₂ := by
  obtain ⟨l,h⟩ := h
  obtain ⟨z,l₁,l₂,q₂,q₁,h₁,h₂,-,e⟩ := (split_moves has hst).mp h
  exact ⟨z,q₁,q₂,⟨l₁,h₁⟩,⟨l₂,h₂⟩,e.trans (add_comm ..)⟩

lemma hop_stay (hn : good n) (a t : Time) (x : ℤ) : ∃ q, Hop n a t x x q := by
  obtain ⟨cs,q,h,_⟩ := self_route (flow_answer reads_raise hn (marks full) a 0 t x)
  exact ⟨_,cs,⟨q,h⟩,rfl⟩

lemma hop_self (h : Hop n t t y x q) : x = y ∧ q = 0 := by
  obtain ⟨_,⟨_,h⟩,rfl⟩ := h
  cases h with
  | stop => simp [reward]
  | step hu => exact (hu.1.not_ge hu.2).elim

lemma Hop.nonneg (h : Hop n a t y x q) : 0 ≤ q :=
  values_nonneg (by constructor <;> norm_num : (3/4 : ℝ) ∈ Icc 0 1) h

lemma score_greatest (hn : good n) (t : Time) (b : ℝ) (y : ℤ) :
    IsGreatest {r | ∃ x v, Hop n 0 t y x v ∧ r = v + b * ((x : ℝ) - y)}
      (score (3/4) n full y (initialWindow t) .output b) := by
  have hm := run_max (ρ := 3/4) (b := full) (s := 0) (t := t) (y := y) hn (fun x => b * x)
  rw [← (scoreMaxima (3/4) (by constructor <;> norm_num) n hn full y (initialWindow t) b).1]
  change IsGreatest _ (run (3/4) n full 0 (fun x => b * x) t y - b * y)
  constructor
  · obtain ⟨x, v, cs, hv, h⟩ := hm.1
    exact ⟨x,v,⟨cs,hv⟩,by rw [h]; ring⟩
  · rintro r ⟨x,v,⟨cs,hv⟩,rfl⟩
    have := hm.2 ⟨x,v,cs,hv,rfl⟩
    linarith

variable {Ω : Type*} {N : Ω → Counts}

/-- The score of a missing connection is encoded as −1. -/
def test (t : Time) (x y : ℤ) (c : ℝ) : Set Counts :=
  {m | 0 ≤ pairRead (3/4) (initialWindow t) m x y ∧ c < pairRead (3/4) (initialWindow t) m x y}

lemma test_meas (t : Time) (x y : ℤ) (c : ℝ) : MeasurableSet (test t x y c) :=
  (measurableSet_le measurable_const (pairRead_meas _ _ _ _)).inter
    (measurableSet_lt measurable_const (pairRead_meas _ _ _ _))

def reach (N : Ω → Counts) (a t : Time) (y x : ℤ) (c : ℝ) : Set Ω :=
  (cutCounts (t-a) ∘ elapsed a ∘ N) ⁻¹' test (t-a) x y c

theorem reach_iff {ω : Ω} (hn : good (N ω)) (hat : a ≤ t) {c : ℝ} :
    ω ∈ reach N a t y x c ↔ ∃ q, c < q ∧ Hop (N ω) a t y x q := by
  let w : Window := ⟨(a,t),hat⟩
  have eq : moveWindow a (initialWindow (t-a)) = w := by
    exact Subtype.ext (Prod.ext (add_zero a) (add_tsub_cancel_of_le hat))
  have ep : pairRead (3/4) (initialWindow (t-a)) (cutCounts (t-a) (elapsed a (N ω))) x y =
      pairValue (3/4) (N ω) w x y := by
    rw [pairRead_cut (a := t-a) (by exact le_rfl),pairRead_eq (by constructor <;> norm_num) (elapsed_good hn a),pair_elapsed hn,eq]
  simp only [reach,mem_preimage,comp_apply,test,mem_ofPred_eq,ep]
  constructor
  · rintro ⟨h₀,hc⟩
    exact ⟨_,hc,((best_coe hn hat).mp ((pair_coe (w := w) (by constructor <;> norm_num)).mpr ⟨h₀,rfl⟩)).1⟩
  · rintro ⟨q,hq,h⟩
    have hv := le_best hn hat (show q ∈ valuesAt (3/4) (N ω) full a t x y from h)
    obtain ⟨v,he⟩ := WithBot.ne_bot_iff_exists.mp
      (ne_bot_of_gt ((WithBot.bot_lt_coe q).trans_le hv))
    rw [← he,WithBot.coe_le_coe] at hv
    have e := (pair_coe (w := w) (by constructor <;> norm_num : (3/4:ℝ) ∈ Icc 0 1)).mp he.symm
    exact ⟨e.2.symm ▸ e.1,by rw [e.2]; exact hq.trans_le hv⟩

lemma reach_future (a t : Time) (y x : ℤ) (c : ℝ) :
    MeasurableSet[Future N a] (reach N a t y x c) := by
  have e : elapsed a ∘ N = (fun V : Time → Counts => V a) ∘ (after a ∘ N) := by
    funext ω
    simp [after]
  unfold reach
  rw [e]
  exact ((cutCounts_meas _).comp ((measurable_pi_apply a).comp
    (comap_measurable (after a ∘ N)))) (test_meas _ _ _ _)

lemma reach_past (hat : a ≤ t) (hts : t ≤ s) (y x : ℤ) (c : ℝ) :
    MeasurableSet[Past N s] (reach N a t y x c) := by
  have e : cutCounts (t-a) ∘ elapsed a ∘ N = slabCounts a t ∘ (cutCounts s ∘ N) := by
    funext ω
    exact (slab_cut hat).symm.trans (slab_slab hat hts).symm
  unfold reach
  rw [e]
  have hm : Measurable (slabCounts a t) := by unfold slabCounts; fun_prop
  exact (hm.comp (comap_measurable _)) (test_meas _ _ _ _)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The event A of the future is covered by countably many events R of the future. After
R i the event B i of the past has probability at most ε. -/
theorem restart_split {ι : Type*} [Countable ι] (h : Clocks P N) (s : Time) {A : Set Ω}
    {R B : ι → Set Ω} {ε : ℝ≥0∞} (hA : MeasurableSet[Future N s] A)
    (hR : ∀ i, MeasurableSet[Future N s] (R i)) (hB : ∀ i, MeasurableSet[Past N s] (B i))
    (hε : ∀ i, P (B i) ≤ ε) :
    ∃ D : ι → Set Ω, (∀ i, D i ⊆ R i) ∧ (⋃ i, D i) = ⋃ i, R i ∧
      P (⋃ i, A ∩ D i ∩ B i) ≤ ε * P A := by
  classical
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat ι
  let D (i : ι) : Set Ω := R i \ ⋃ j, ⋃ _ : f j < f i, R j
  have hD (i : ι) : MeasurableSet[Future N s] (D i) :=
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
theorem restart_le {ι : Type*} [Countable ι] (h : Clocks P N) (s : Time) {A U : Set Ω}
    {R B : ι → Set Ω} {ε : ℝ≥0∞} (hA : MeasurableSet[Future N s] A)
    (hR : ∀ i, MeasurableSet[Future N s] (R i)) (hB : ∀ i, MeasurableSet[Past N s] (B i))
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
theorem stop_le {ι : Type*} [Countable ι] (h : Clocks P N) (s : ℕ → Time) (K : Finset ℕ)
    {A : ℕ → Set Ω} {T : Set Ω} {R B : ℕ → ι → Set Ω}
    (hA : ∀ k ∈ K, MeasurableSet[Future N (s k)] (A k))
    (dis : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → Disjoint (A k) (A l))
    (hR : ∀ k ∈ K, ∀ i, MeasurableSet[Future N (s k)] (R k i))
    (hB : ∀ k ∈ K, ∀ i, MeasurableSet[Past N (s k)] (B k i))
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

end TetrominoDeposition.Sh.Upright.Equilibrium.Rays.Tail

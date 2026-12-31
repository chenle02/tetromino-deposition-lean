/-
Le Chen. Second statement. Countable tests for the good set and the good fillings, and
the measurability of the maps. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OperationsMaps
public import TetrominoDeposition.Graphical.Selection

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory
open scoped NNReal Classical Topology

namespace TetrominoDeposition.Exchange.Ops

open Shells Shells.Fresh
open Cell (AxisZ RecordZ Copies Horizon Tag splice refill exchangeAt fillAt)
open Graphical (test_forall test_imp test_const)

variable {f g : ℝ≥0 → ℤ} {t : ℝ≥0}

/-! ### Two channels -/

/-- An increase of f at t. -/
def Rise (f : ℝ≥0 → ℤ) (t : ℝ≥0) : Prop := 0 < t ∧ ∀ s < t, f s < f t

/-- The value at a rational time. -/
abbrev at' (f : ℝ≥0 → ℤ) (r : ℚ) : ℤ := f (r:ℝ).toNNReal

/-- The time at which a channel first exceeds the level i. -/
lemma first_time (hf : Channel f) {i : ℕ} {u : ℝ≥0} (hu : (i:ℤ) < f u) :
    ∃ t, Rise f t ∧ ∀ s, (i:ℤ) < f s ↔ t ≤ s := by
  let S : Set ℝ≥0 := {s | (i:ℤ) < f s}
  have hS : S.Nonempty := ⟨u,hu⟩
  have ht : (i:ℤ) < f (sInf S) := by
    by_contra hn
    obtain ⟨c,hc,hcc⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp (hf.right (sInf S))
    obtain ⟨s,hs,hsc⟩ := exists_lt_of_csInf_lt hS hc
    rcases (csInf_le (OrderBot.bddBelow S) hs).eq_or_lt with e | e
    · exact hn (e ▸ hs)
    · exact hn ((hcc ⟨e,hsc⟩ : f s = f (sInf S)) ▸ hs)
  have key (s : ℝ≥0) : (i:ℤ) < f s ↔ sInf S ≤ s :=
    ⟨fun h => csInf_le (OrderBot.bddBelow S) h,fun h => ht.trans_le (hf.mono h)⟩
  refine ⟨sInf S,⟨pos_iff_ne_zero.mpr fun e => ?_,fun s hs => ?_⟩,key⟩
  · rw [e,hf.zero] at ht
    omega
  · have := mt (key s).mp hs.not_ge
    omega

lemma Rise.level (hf : Channel f) (h : Rise f t) : ∃ i : ℕ, ∀ s, (i:ℤ) < f s ↔ t ≤ s := by
  have h0 := h.2 0 h.1
  rw [hf.zero] at h0
  refine ⟨(f t - 1).toNat,fun s => ?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  constructor
  · intro k
    by_contra hn
    have := h.2 s (not_le.mp hn)
    omega
  · intro k
    have := hf.mono k
    omega

lemma rational_eq {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t)
    (h : ∀ r : ℚ, s ≤ (r:ℝ).toNNReal ↔ t ≤ (r:ℝ).toNNReal) : s = t := by
  have key {s t : ℝ≥0} (ht : 0 < t)
      (h : ∀ r : ℚ, s ≤ (r:ℝ).toNNReal → t ≤ (r:ℝ).toNNReal) : t ≤ s := by
    by_contra hn
    obtain ⟨r,h1,h2⟩ := exists_rat_btwn (show (s:ℝ) < t from not_le.mp hn)
    have := h r (by simpa using Real.toNNReal_mono h1.le)
    exact h2.not_ge ((Real.le_toNNReal_iff_coe_le' ht).mp this)
  exact le_antisymm (key hs fun r => (h r).mpr) (key ht fun r => (h r).mp)

/-- Some level of f and some level of g are exceeded at the same rational times. -/
def Same (f g : ℝ≥0 → ℤ) : Prop :=
  ∃ i j : ℕ, ∃ q : ℚ, (i:ℤ) < at' f q ∧ ∀ r : ℚ, (i:ℤ) < at' f r ↔ (j:ℤ) < at' g r

lemma rational_after (t : ℝ≥0) : ∃ q : ℚ, t ≤ (q:ℝ).toNNReal := by
  obtain ⟨q,hq⟩ := exists_rat_gt (t:ℝ)
  exact ⟨q,by simpa using Real.toNNReal_mono hq.le⟩

lemma same_iff (hf : Channel f) (hg : Channel g) : Same f g ↔ ∃ t, Rise f t ∧ Rise g t := by
  constructor
  · rintro ⟨i,j,q,hq,h⟩
    obtain ⟨t,ht,h1⟩ := first_time hf hq
    obtain ⟨s,hs,h2⟩ := first_time hg ((h q).mp hq)
    obtain rfl := rational_eq ht.1 hs.1 fun r => (h1 _).symm.trans ((h r).trans (h2 _))
    exact ⟨t,ht,hs⟩
  · rintro ⟨t,h1,h2⟩
    obtain ⟨i,hi⟩ := h1.level hf
    obtain ⟨j,hj⟩ := h2.level hg
    obtain ⟨q,hq⟩ := rational_after t
    exact ⟨i,j,q,(hi _).mpr hq,fun r => (hi _).trans (hj _).symm⟩

/-- Some level of f is exceeded exactly from t on, at rational times. -/
def Hits (f : ℝ≥0 → ℤ) (t : ℝ≥0) : Prop :=
  0 < t ∧ ∃ i : ℕ, (∃ q : ℚ, (i:ℤ) < at' f q) ∧ ∀ r : ℚ, (i:ℤ) < at' f r ↔ t ≤ (r:ℝ).toNNReal

lemma hits_iff (hf : Channel f) : Hits f t ↔ Rise f t := by
  constructor
  · rintro ⟨ht,i,⟨q,hq⟩,h⟩
    obtain ⟨s,hs,h1⟩ := first_time hf hq
    obtain rfl := rational_eq hs.1 ht fun r => (h1 _).symm.trans (h r)
    exact hs
  · intro h
    obtain ⟨i,hi⟩ := h.level hf
    obtain ⟨q,hq⟩ := rational_after t
    exact ⟨h.1,i,⟨q,(hi _).mpr hq⟩,fun r => hi _⟩

/-! ### Pairs of views -/

/-- The conditions on a record except that two sites may launch at one time. -/
def Loose (x : RecordZ) : Prop :=
  (∀ p, Channel (x p)) ∧ ∀ p (T : ℝ≥0), {t | t ≤ T ∧ Jump x p t}.Finite

variable {x y : RecordZ} {X Y : AxisZ} {W : Copies} {a a' : ℝ} {b : Horizon}

lemma loose_simple (hx : Simple x) : Loose x := ⟨hx.channel,hx.finite⟩

lemma loose_splice (hx : Simple x) (hy : Simple y) : Loose (splice b x y) := by
  have h0 : ∀ q, (0 : Horizon) q ≤ b q := fun _ => zero_le
  refine ⟨fun p => ?_,fun p T => ?_⟩
  · rw [splice_mix (fun p => (hx.channel p).zero) fun p => (hy.channel p).zero,mix_cut h0 x y p]
    exact (hx.channel p).cut (h0 p) (hy.channel p)
  · refine ((hx.finite p T).union (hy.finite p T)).subset ?_
    rintro t ⟨hT,hj⟩
    rw [splice_jump hx hy] at hj
    split_ifs at hj
    · exact .inr ⟨hT,hj⟩
    · exact .inl ⟨hT,hj⟩

def LooseAxis (X : AxisZ) : Prop := Loose X.1 ∧ Loose X.2

lemma loose_axis (hX : RegularAxis X) : LooseAxis X :=
  ⟨loose_simple (axis_simple.mp hX).1,loose_simple (axis_simple.mp hX).2⟩

lemma loose_refill (hX : RegularAxis X) (hY : RegularAxis Y) : LooseAxis (refill b X Y) :=
  ⟨loose_splice (axis_simple.mp hX).1 (axis_simple.mp hY).1,
    loose_splice (axis_simple.mp hX).2 (axis_simple.mp hY).2⟩

def Apart (x : RecordZ) : Prop := ∀ p q, p ≠ q → ¬ Same (x p) (x q)

lemma apart_iff (hx : Loose x) : Apart x ↔ Simple x := by
  constructor
  · intro h
    refine ⟨hx.1,fun p q t hp hq => ?_,hx.2⟩
    by_contra hn
    exact h p q hn ((same_iff (hx.1 p) (hx.1 q)).mpr ⟨t,hp,hq⟩)
  · intro h p q hn hs
    obtain ⟨t,hp,hq⟩ := (same_iff (hx.1 p) (hx.1 q)).mp hs
    exact hn (h.apart p q t hp hq)

/-- The test for a launch at time t. -/
def Fires (X : AxisZ) (t : ℝ) (k : Tag) : Prop :=
  (0 < t ∧ Hits (X.1 k) t.toNNReal) ∨ (¬ 0 < t ∧ Hits (X.2 k) (-t).toNNReal)

lemma fires_iff (hX : RegularAxis X) (t : ℝ) (k : Tag) : Fires X t k ↔ Launch X t k := by
  obtain ⟨h1,h2⟩ := axis_simple.mp hX
  rw [launch_jump hX,Fires,hits_iff (h1.channel k),hits_iff (h2.channel k)]
  by_cases h : 0 < t
  · simp only [h,true_and,not_true_eq_false,false_and,or_false,ite_true]; rfl
  · simp only [h,false_and,not_false_eq_true,true_and,false_or,ite_false]; rfl

/-- The countable test for a pair of views of a good point. -/
def Test (a a' : ℝ) (W : Copies) : Prop :=
  ((Apart W.1.1 ∧ Apart W.1.2) ∧ Apart W.2.1 ∧ Apart W.2.2) ∧
  (∀ k, (¬ Fires W.1 (-a) k ∧ ¬ Fires W.1 (-a') k) ∧ ¬ Fires W.2 (-a) k ∧ ¬ Fires W.2 (-a') k) ∧
  ∀ p q, ¬ Same (W.1.1 p) (W.2.1 q) ∧ ¬ Same (W.1.2 p) (W.2.2 q)

lemma test_iff (h1 : LooseAxis W.1) (h2 : LooseAxis W.2) : Test a a' W ↔ W ∈ Views a a' := by
  have e : ((Apart W.1.1 ∧ Apart W.1.2) ∧ Apart W.2.1 ∧ Apart W.2.2) ↔
      RegularAxis W.1 ∧ RegularAxis W.2 := by
    rw [apart_iff h1.1,apart_iff h1.2,apart_iff h2.1,apart_iff h2.2,axis_simple,axis_simple]
  unfold Test Views Clean
  rw [e]
  refine and_congr_right fun ⟨r1,r2⟩ => and_congr ?_ ?_
  · simp only [fires_iff r1,fires_iff r2,and_assoc]
  · constructor
    · intro h t p q hp hq
      rw [launch_jump r1] at hp
      rw [launch_jump r2] at hq
      split_ifs at hp hq
      · exact (h p q).1 ((same_iff (h1.1.1 p) (h2.1.1 q)).mpr ⟨_,hp,hq⟩)
      · exact (h p q).2 ((same_iff (h1.2.1 p) (h2.2.1 q)).mpr ⟨_,hp,hq⟩)
    · intro h p q
      constructor <;> intro hs
      · obtain ⟨t,hp,hq⟩ := (same_iff (h1.1.1 p) (h2.1.1 q)).mp hs
        exact h t p q ((jump_first r1 p t).mp hp).2 ((jump_first r2 q t).mp hq).2
      · obtain ⟨t,hp,hq⟩ := (same_iff (h1.2.1 p) (h2.2.1 q)).mp hs
        exact h _ p q ((jump_second r1 p t).mp hp) ((jump_second r2 q t).mp hq)

/-! ### Measurability of the tests -/

section Meas

variable {S : Type*} [MeasurableSpace S]

lemma test_exists {ι : Type*} [Countable ι] {p : S → ι → Prop}
    (h : ∀ i, MeasurableSet {s | p s i}) : MeasurableSet {s | ∃ i, p s i} := by
  have : {s | ∃ i, p s i} = ⋃ i, {s | p s i} := by ext; simp
  rw [this]
  exact MeasurableSet.iUnion h

lemma test_and {p q : S → Prop} (hp : MeasurableSet {s | p s}) (hq : MeasurableSet {s | q s}) :
    MeasurableSet {s | p s ∧ q s} := hp.inter hq

lemma test_iff_meas {p q : S → Prop} (hp : MeasurableSet {s | p s}) (hq : MeasurableSet {s | q s}) :
    MeasurableSet {s | p s ↔ q s} := by
  simp only [iff_iff_implies_and_implies]
  exact (test_imp hp hq).inter (test_imp hq hp)

lemma value_meas {F : S → ℝ≥0 → ℤ} (hF : Measurable F) (i : ℕ) (r : ℚ) :
    MeasurableSet {s | (i:ℤ) < at' (F s) r} :=
  measurableSet_lt measurable_const ((measurable_pi_apply _).comp hF)

lemma same_meas {F H : S → ℝ≥0 → ℤ} (hF : Measurable F) (hH : Measurable H) :
    MeasurableSet {s | Same (F s) (H s)} :=
  test_exists fun i => test_exists fun j => test_exists fun q => (value_meas hF i q).inter
    (test_forall fun r => test_iff_meas (value_meas hF i r) (value_meas hH j r))

lemma hits_meas {F : S → ℝ≥0 → ℤ} (hF : Measurable F) {T : S → ℝ≥0} (hT : Measurable T) :
    MeasurableSet {s | Hits (F s) (T s)} :=
  (measurableSet_lt measurable_const hT).inter (test_exists fun i =>
    (test_exists fun q => value_meas hF i q).inter (test_forall fun r =>
      test_iff_meas (value_meas hF i r) (measurableSet_le hT measurable_const)))

lemma apart_meas {F : S → RecordZ} (hF : Measurable F) : MeasurableSet {s | Apart (F s)} :=
  test_forall fun p => test_forall fun q => test_imp (test_const _)
    (same_meas ((measurable_pi_apply p).comp hF) ((measurable_pi_apply q).comp hF)).compl

lemma fires_meas {F : S → AxisZ} (hF : Measurable F) {T : S → ℝ} (hT : Measurable T) (k : Tag) :
    MeasurableSet {s | Fires (F s) (T s) k} := by
  have h0 : MeasurableSet {s | 0 < T s} := measurableSet_lt measurable_const hT
  exact (h0.inter (hits_meas ((measurable_pi_apply k).comp hF.fst) hT.real_toNNReal)).union
    (h0.compl.inter (hits_meas ((measurable_pi_apply k).comp hF.snd) hT.neg.real_toNNReal))

lemma test_meas {F : S → Copies} (hF : Measurable F) {T T' : S → ℝ} (hT : Measurable T)
    (hT' : Measurable T') : MeasurableSet {s | Test (T s) (T' s) (F s)} := by
  have h1 := hF.fst
  have h2 := hF.snd
  have ev (p : Tag) {K : S → RecordZ} (hK : Measurable K) : Measurable fun s => K s p :=
    (measurable_pi_apply p).comp hK
  refine test_and (test_and (test_and (apart_meas h1.fst) (apart_meas h1.snd))
    (test_and (apart_meas h2.fst) (apart_meas h2.snd))) (test_and ?_ ?_)
  · exact test_forall fun k => test_and (test_and (fires_meas h1 hT.neg k).compl
      (fires_meas h1 hT'.neg k).compl)
        (test_and (fires_meas h2 hT.neg k).compl (fires_meas h2 hT'.neg k).compl)
  · exact test_forall fun p => test_forall fun q =>
      test_and (same_meas (ev p h1.fst) (ev q h2.fst)).compl
        (same_meas (ev p h1.snd) (ev q h2.snd)).compl

end Meas

end TetrominoDeposition.Exchange.Ops

/-
Le Chen. The ordinary step at a launch as a measurable test of the clock field and the launch
time, and the Mecke identity for it at each tag. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementField
public import TetrominoDeposition.Cell.InsertClosure
public import TetrominoDeposition.Graphical.Regular

@[expose] public section
noncomputable section

open Function Set MeasureTheory

open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {n : Counts} {B : Bits} {t u : Time} {x : ClockField} {K K' : List Key}

/-! ### Reading the field at fixed times only -/

/-- The counts of a field: the sum of its two marked streams. -/
def countsOf (x : ClockField) : Counts := fun i s => x (i,true) s + x (i,false) s

lemma countsOf_meas : Measurable countsOf := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun s => ?_
  have h1 : Measurable fun x : ClockField => x (i,true) s :=
    (measurable_pi_apply s).comp (measurable_pi_apply (i,true))
  have h2 : Measurable fun x : ClockField => x (i,false) s :=
    (measurable_pi_apply s).comp (measurable_pi_apply (i,false))
  exact h1.add h2

lemma countsOf_eval_meas (i : ℤ) (s : Time) : Measurable (fun x => countsOf x i s) :=
  (measurable_pi_apply s).comp ((measurable_pi_apply i).comp countsOf_meas)

lemma countsOf_field (hn : regular n) (B : Bits) : countsOf (fieldOf n B) = n :=
  funext fun i => funext fun s => (decomposition n hn B).1 i s

/-- The time of a key, read from the field with horizon t. -/
def keyStamp (x : ClockField) (t : Time) (z : Key) : Time := stamp (countsOf x) t z

lemma keyStamp_meas (t : Time) (z : Key) : Measurable (fun x => keyStamp x t z) :=
  (measurable_arrival z.1 t z.2).comp countsOf_meas

lemma point_meas (p : Tag) (T : Time) (k : ℕ) : Measurable (fun x : ClockField => point x p T k) :=
  (measurable_arrival p.1 T k).comp (Measurable.of_eval fun i => measurable_pi_apply (i,p.2))

/-- The set of fields where the key's time is a launch of the E stream. -/
def markSet (t : Time) (z : Key) : Set ClockField :=
  {x | ∃ k < x (z.1,true) t, point x (z.1,true) t k = keyStamp x t z}

lemma markSet_meas (t : Time) (z : Key) : MeasurableSet (markSet t z) := by
  have : markSet t z = ⋃ k : ℕ, ({x : ClockField | k < x (z.1,true) t} ∩
      {x | point x (z.1,true) t k = keyStamp x t z}) := by
    ext x; simp [markSet]
  rw [this]
  exact MeasurableSet.iUnion fun k =>
    (measurableSet_lt measurable_const ((measurable_pi_apply t).comp (measurable_pi_apply _))).inter
      (measurableSet_eq_fun (point_meas _ _ _) (keyStamp_meas _ _))

open scoped Classical in
/-- The mark of a key, read from the field. -/
def bitsOf (x : ClockField) (t : Time) (z : Key) : Bool := decide (x ∈ markSet t z)

lemma bitsOf_meas (t : Time) (z : Key) : Measurable (fun x => bitsOf x t z) := by
  refine measurable_to_bool ?_
  have : (fun x => bitsOf x t z) ⁻¹' {true} = markSet t z := by ext x; simp [bitsOf]
  rw [this]
  exact markSet_meas t z

open scoped Classical in
/-- On the field of regular clocks the marks of the counted keys are read back. -/
lemma bitsOf_field (hn : regular n) (B : Bits) {i : ℤ} {j : ℕ} (hj : j < n i t) :
    bitsOf (fieldOf n B) t (i,j) = B (i,j) := by
  have hs : ∀ v, keyStamp (fieldOf n B) t (i,j) = v ↔ stamp n t (i,j) = v := by
    intro v; rw [keyStamp, countsOf_field hn]
  cases hb : B (i,j) with
  | true =>
    obtain ⟨h1, h2⟩ := point_key hn B hj
    simp only [hb] at h1 h2
    rw [bitsOf]
    exact decide_eq_true (show fieldOf n B ∈ markSet t (i,j) from
      ⟨_, h1, h2.trans ((hs _).mpr rfl).symm⟩)
  | false =>
    rw [bitsOf]
    refine decide_eq_false ?_
    rintro ⟨k, hk, he⟩
    have hreg := ((decomposition n hn B).2 true).1
    obtain ⟨hr, _⟩ := arrival_spec hreg hk
    change ring (stream true n B) i (point (fieldOf n B) (i,true) t k) at hr
    rw [he, keyStamp, countsOf_field hn] at hr
    obtain ⟨_, hm⟩ := (stream_ring hn B true).mp hr
    have hl : leftLim (n i) (stamp n t (i,j)) = j := (arrival_spec hn hj).2
    rw [hl, hb] at hm
    exact Bool.false_ne_true hm

/-! ### The keys of the box, sorted by time -/

variable (d : ℤ) (L : ℕ)

def activeOf (x : ClockField) (t : Time) : Finset Key :=
  activeSlots (Finset.Ico d (d+L)) 0 t (countsOf x)

/-- K lists the counted keys of the box, latest first. -/
def SortedKeys (x : ClockField) (t : Time) (K : List Key) : Prop :=
  K.toFinset = activeOf d L x t ∧ K.Nodup ∧ K.Pairwise fun a b => keyStamp x t b < keyStamp x t a

lemma sortedKeys_unique (g : SortedKeys d L x t K) (g' : SortedKeys d L x t K') : K = K' := by
  have e : K.reverse = K'.reverse := time_lt_unique (keyStamp x t)
    (List.pairwise_reverse.mpr g.2.2) (List.pairwise_reverse.mpr g'.2.2)
    (by intro z; rw [List.mem_reverse, List.mem_reverse, ← List.mem_toFinset, g.1, ← g'.1,
      List.mem_toFinset])
  exact List.reverse_injective e

open scoped Classical in
def keysOf (x : ClockField) (t : Time) : List Key :=
  if h : ∃ K, SortedKeys d L x t K then h.choose else []

lemma keysOf_eq (g : SortedKeys d L x t K) : keysOf d L x t = K := by
  have h : ∃ K, SortedKeys d L x t K := ⟨K, g⟩
  rw [keysOf, dite_eq_left_of_eq_true (eq_true h)]
  exact sortedKeys_unique d L h.choose_spec g

lemma activeOf_set (t : Time) (S : Finset Key) : MeasurableSet {x | activeOf d L x t = S} := by
  have : {x | activeOf d L x t = S} = ⋂ z : Key, {x | z ∈ S ↔
      (z.1 ∈ Finset.Ico d (d+L) ∧ countsOf x z.1 0 ≤ z.2 ∧ z.2 < countsOf x z.1 t)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, activeOf, Finset.ext_iff, mem_activeSlots]
    exact ⟨fun h z => (h z).symm, fun h z => (h z).symm⟩
  rw [this]
  refine MeasurableSet.iInter fun z => ?_
  have hq : MeasurableSet {x : ClockField |
      z.1 ∈ Finset.Ico d (d+L) ∧ countsOf x z.1 0 ≤ z.2 ∧ z.2 < countsOf x z.1 t} :=
    (MeasurableSet.const _).inter ((measurableSet_le (countsOf_eval_meas _ _) measurable_const).inter
      (measurableSet_lt measurable_const (countsOf_eval_meas _ _)))
  by_cases hz : z ∈ S
  · convert hq using 1
    ext x; simp only [mem_ofPred_eq, hz, true_iff]
  · convert hq.compl using 1
    ext x; simp only [mem_ofPred_eq, mem_compl_iff, hz, false_iff]

lemma pairwise_set {α : Type*} [MeasurableSpace α] (R : Key → Key → α → Prop)
    (hR : ∀ a b, MeasurableSet {x | R a b x}) (K : List Key) :
    MeasurableSet {x | K.Pairwise fun a b => R a b x} := by
  induction K with
  | nil => simp
  | cons a K ih =>
    simp only [List.pairwise_cons, ofPred_and]
    refine MeasurableSet.inter ?_ ih
    have : {x | ∀ b ∈ K, R a b x} = ⋂ b ∈ K.toFinset, {x | R a b x} := by
      ext x; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun b _ => hR a b

lemma sortedKeys_set (t : Time) (K : List Key) : MeasurableSet {x | SortedKeys d L x t K} := by
  simp only [SortedKeys, ofPred_and]
  refine MeasurableSet.inter ?_ ((MeasurableSet.const _).inter ?_)
  · convert activeOf_set d L t K.toFinset using 1
    ext x; simp only [mem_ofPred_eq]; exact eq_comm
  · exact pairwise_set _ (fun a b => measurableSet_lt (keyStamp_meas t b) (keyStamp_meas t a)) K

lemma keysOf_set (t : Time) (K : List Key) : MeasurableSet {x | keysOf d L x t = K} := by
  have : {x | keysOf d L x t = K} = {x | SortedKeys d L x t K} ∪
      {x | K = [] ∧ ¬ ∃ K', SortedKeys d L x t K'} := by
    ext x
    simp only [mem_ofPred_eq, mem_union]
    by_cases h : ∃ K', SortedKeys d L x t K'
    · rw [keysOf, dite_eq_left_of_eq_true (eq_true h)]
      constructor
      · intro e; left; exact e ▸ h.choose_spec
      · rintro (g | ⟨_, h'⟩)
        · exact sortedKeys_unique d L h.choose_spec g
        · exact absurd h h'
    · rw [keysOf, dite_eq_right_of_eq_false (eq_false h)]
      constructor
      · intro e; right; exact ⟨e.symm, h⟩
      · rintro (g | ⟨e, _⟩)
        · exact absurd ⟨K, g⟩ h
        · exact e.symm
  rw [this, ofPred_and]
  refine (sortedKeys_set d L t K).union ((MeasurableSet.const _).inter ?_)
  have : {x | ¬ ∃ K', SortedKeys d L x t K'} = (⋃ K' : List Key, {x | SortedKeys d L x t K'})ᶜ := by
    ext x; simp
  rw [this]
  exact (MeasurableSet.iUnion fun K' => sortedKeys_set d L t K').compl

/-! ### The data read by the test -/

/-- For each counted key: its mark, whether it is after u, whether before u. -/
def keyData (t : Time) (z : Key) (p : ClockField × Time) : Key × Bool × Bool × Bool :=
  (z, bitsOf p.1 t z, decide (p.2 < keyStamp p.1 t z), decide (keyStamp p.1 t z < p.2))

def launchData (t : Time) (p : ClockField × Time) : List (Key × Bool × Bool × Bool) :=
  (keysOf d L p.1 t).map fun z => keyData t z p

omit L in
lemma keyData_meas (t : Time) (z : Key) : Measurable (keyData t z) := by
  refine measurable_const.prodMk (((bitsOf_meas t z).comp measurable_fst).prodMk
    ((measurable_to_bool ?_).prodMk (measurable_to_bool ?_)))
  · have : (fun p : ClockField × Time => decide (p.2 < keyStamp p.1 t z)) ⁻¹' {true} =
        {p | p.2 < keyStamp p.1 t z} := by ext; simp
    rw [this]; exact measurableSet_lt measurable_snd ((keyStamp_meas t z).comp measurable_fst)
  · have : (fun p : ClockField × Time => decide (keyStamp p.1 t z < p.2)) ⁻¹' {true} =
        {p | keyStamp p.1 t z < p.2} := by ext; simp
    rw [this]; exact measurableSet_lt ((keyStamp_meas t z).comp measurable_fst) measurable_snd

omit L in
lemma map_set {α β : Type*} [MeasurableSpace α] (g : Key → α → β)
    (hg : ∀ z v, MeasurableSet {x | g z x = v}) (K : List Key) (l : List β) :
    MeasurableSet {x | K.map (fun z => g z x) = l} := by
  induction K generalizing l with
  | nil => simp only [List.map_nil]; exact MeasurableSet.const _
  | cons z K ih =>
    cases l with
    | nil => simp
    | cons v l =>
      simp only [List.map_cons, List.cons.injEq, ofPred_and]
      exact (hg z v).inter (ih l)

lemma launchData_set (t : Time) (l : List (Key × Bool × Bool × Bool)) :
    MeasurableSet {p | launchData d L t p = l} := by
  have : {p | launchData d L t p = l} = (Prod.fst ⁻¹' {x | keysOf d L x t = l.map Prod.fst}) ∩
      {p | (l.map Prod.fst).map (fun z => keyData t z p) = l} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, launchData]
    have key : ∀ K : List Key, (K.map fun z => keyData t z p).map Prod.fst = K := by
      intro K; simp [List.map_map, Function.comp_def, keyData]
    constructor
    · intro h
      have h1 : keysOf d L p.1 t = l.map Prod.fst := by rw [← h, key]
      exact ⟨h1, by rw [← h1]; exact h⟩
    · rintro ⟨h1, h2⟩
      rw [h1]; exact h2
  rw [this]
  refine (measurable_fst (keysOf_set d L t _)).inter (map_set _ (fun z v => ?_) _ _)
  exact keyData_meas t z (measurableSet_singleton v)

lemma launchData_meas (t : Time) :
    @Measurable _ _ _ ⊤ (launchData d L t) := by
  intro s _
  rw [← Set.biUnion_preimage_singleton]
  exact MeasurableSet.biUnion s.to_countable fun l _ => launchData_set d L t l

/-! ### The test -/

variable [NeZero L]

/-- The ordinary step for given strict prefix and strict suffix words. -/
def wordTerm (y : ℤ) (b : ℝ) (pre suf : List Launch) (i : ℤ) (e : Bool) : ℝ :=
  let r := pre.foldl (boxSend d L) (runPair y 0 b)
  holeTerm (score r.original) r.cut i e
    ((moved d L (boxSend d L r (some i, e)) suf).foldr readRow flat)

omit [NeZero L] in
lemma launchTerm_eq (y : ℤ) (b : ℝ) (n : Counts) (B : Bits) (t u : Time) (i : ℤ) (e : Bool) :
    launchTerm d L y b n B t u i e =
      wordTerm d L y b (boxWord d L n B u t) (boxBefore d L n B u) i e := rfl

def readData (y : ℤ) (b : ℝ) (i : ℤ) (e : Bool) (l : List (Key × Bool × Bool × Bool)) : ℝ≥0∞ :=
  ENNReal.ofReal (wordTerm d L y b
    ((l.filter (·.2.2.1)).map fun q => dec d L (q.1.1, q.2.1))
    ((l.filter (·.2.2.2)).map fun q => dec d L (q.1.1, q.2.1)) i e)

/-- The test of `Insertion` for the tag (i, e): a function of the field and
the time of the distinguished launch. -/
def launchTest (y : ℤ) (b : ℝ) (t : Time) (i : ℤ) (e : Bool) (p : ClockField × Time) : ℝ≥0∞ :=
  readData d L y b i e (launchData d L t p)

omit [NeZero L] in
lemma launchTest_meas (y : ℤ) (b : ℝ) (t : Time) (i : ℤ) (e : Bool) :
    Measurable (launchTest d L y b t i e) := by
  let _ : MeasurableSpace (List (Key × Bool × Bool × Bool)) := ⊤
  exact measurable_from_top.comp (launchData_meas d L t)

/-! ### The test agrees with the step -/

omit L [NeZero L] in
lemma filter_after {α : Type*} (f : α → Time) {l : List α}
    (hl : l.Pairwise fun a b => f b < f a) (m : ℕ) (hm : m < l.length) :
    l.filter (fun z => decide (f l[m] < f z)) = l.take m := by
  suffices h : ∀ v, f l[m] = v → l.filter (fun z => decide (v < f z)) = l.take m from h _ rfl
  intro v hv
  conv_lhs => rw [← List.take_append_drop m l]
  subst hv
  rw [List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
  · intro a ha
    have := ((mem_drop_sorted f hl m hm a).mp ha).2
    simpa using this
  · intro a ha
    have := ((mem_take_sorted f hl m hm a).mp ha).2
    simpa using this

omit L [NeZero L] in
lemma filter_before {α : Type*} (f : α → Time) {l : List α}
    (hl : l.Pairwise fun a b => f b < f a) (m : ℕ) (hm : m < l.length) :
    l.filter (fun z => decide (f z < f l[m])) = l.drop (m+1) := by
  suffices h : ∀ v, f l[m] = v → l.filter (fun z => decide (f z < v)) = l.drop (m+1) from h _ rfl
  intro v hv
  conv_lhs => rw [← List.take_append_drop (m+1) l]
  subst hv
  rw [List.pairwise_iff_getElem] at hl
  rw [List.filter_append, List.filter_eq_nil_iff.mpr, List.filter_eq_self.mpr, List.nil_append]
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [List.getElem_drop]
    simpa using hl m (m+1+j) hm (by simp at hj; omega) (by omega)
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [List.getElem_take]
    have hj' : j ≤ m := by simp at hj; omega
    simp only [decide_eq_true_eq, not_lt]
    rcases hj'.lt_or_eq with h | h
    · exact (hl j m (by omega) hm h).le
    · subst h; exact le_rfl

omit [NeZero L] in
/-- At every launch of the field of regular clocks at an ordinary box site,
the test is the ordinary step `launchTerm`. -/
lemma launchTest_eq (hn : regular n) (B : Bits) (y : ℤ) (b : ℝ) (t : Time) {i : ℤ} (e : Bool)
    (hd : d ≤ i) (hi : i < d+L-1) {k : ℕ} (hk : k < fieldOf n B (i,e) t) :
    launchTest d L y b t i e (fieldOf n B, point (fieldOf n B) (i,e) t k) =
      ENNReal.ofReal (launchTerm d L y b n B t (point (fieldOf n B) (i,e) t k) i e) := by
  -- the launch is a key (i, j) of mark e
  have hk' : k < tally e (fun l => B (i,l)) (n i t) := hk
  obtain ⟨j, hj, he, rfl⟩ := tally_onto e (fun l => B (i,l)) (n i t) hk'
  have hpk := (point_key hn B hj).2
  simp only [he] at hpk
  rw [hpk]
  set J := boxSched d L n 0 t
  have g := boxSched_spec d L hn 0 t
  have hmem : (i,j) ∈ J := (g.1 _).mpr ⟨Finset.mem_Ico.mpr ⟨hd, by omega⟩,
    by rw [(hn i).1]; exact Nat.zero_le _, hj⟩
  obtain ⟨m, hm, hJm⟩ := List.mem_iff_getElem.mp hmem
  -- the field reads back the sorted keys and their marks
  have hnd : J.Nodup := g.2.imp fun h => (ne_of_lt h).symm ∘ congrArg (stamp n t)
  have hks : keyStamp (fieldOf n B) t = stamp n t := by
    funext z; rw [keyStamp, countsOf_field hn]
  have hkeys : keysOf d L (fieldOf n B) t = J := by
    refine keysOf_eq d L ⟨?_, hnd, ?_⟩
    · ext z; rw [List.mem_toFinset, g.1 z, activeOf, countsOf_field hn, mem_activeSlots]
    · rw [hks]; exact g.2
  have hbits : ∀ z ∈ J, bitsOf (fieldOf n B) t z = B z := by
    intro z hz
    exact bitsOf_field hn B ((g.1 z).mp hz).2.2
  set v := stamp n t (i,j)
  have hdata : launchData d L t (fieldOf n B, v) =
      J.map fun z => (z, B z, decide (v < stamp n t z), decide (stamp n t z < v)) := by
    rw [launchData, hkeys]
    refine List.map_congr_left fun z hz => ?_
    simp only [keyData, hbits z hz, hks]
  have hv : v = stamp n t J[m] := by rw [hJm]
  rw [launchTest, hdata, readData, launchTerm_eq]
  congr 2
  · -- the strict prefix
    have gt : schedule n (Finset.Ico d (d+L)) v t (J.take m) := hv ▸ g.take hn m hm
    rw [List.filter_map, List.map_map, boxWord, boxSched_eq d L hn gt]
    have := filter_after (stamp n t) g.2 m hm
    rw [← hv] at this
    simp only [comp_def, letters, List.map_map] at this ⊢
    rw [this]
  · -- the strict suffix
    have gd : schedule n (Finset.Ico d (d+L)) 0 v (J.drop m) := hv ▸ g.drop hn m hm
    rw [List.filter_map, List.map_map, boxBefore, boxSched_eq d L hn gd, List.tail_drop]
    have := filter_before (stamp n t) g.2 m hm
    rw [← hv] at this
    simp only [comp_def, letters, List.map_map] at this ⊢
    rw [this]

omit [NeZero L] in
/-- The step reads the marks only on the keys counted by time t. -/
lemma launchTerm_congr (hn : regular n) {B B' : Bits}
    (hB : ∀ z ∈ activeSlots (Finset.Ico d (d+L)) 0 t n, B z = B' z) (y : ℤ) (b : ℝ)
    {u : Time} (hut : u ≤ t) (i : ℤ) (e : Bool) :
    launchTerm d L y b n B t u i e = launchTerm d L y b n B' t u i e := by
  have hpre : boxWord d L n B u t = boxWord d L n B' u t := by
    rw [boxWord, boxWord, letters, letters]
    congr 1
    refine List.map_congr_left fun z hz => ?_
    obtain ⟨hΛ, hu, ht⟩ := ((boxSched_spec d L hn u t).1 z).mp hz
    rw [hB z (mem_activeSlots.mpr ⟨hΛ, by rw [(hn z.1).1]; exact Nat.zero_le _, ht⟩)]
  have hsuf : boxBefore d L n B u = boxBefore d L n B' u := by
    rw [boxBefore, boxBefore, letters, letters]
    congr 1
    refine List.map_congr_left fun z hz => ?_
    obtain ⟨hΛ, h0, hu⟩ := ((boxSched_spec d L hn 0 u).1 z).mp (List.mem_of_mem_tail hz)
    rw [hB z (mem_activeSlots.mpr ⟨hΛ, h0, hu.trans_le ((hn z.1).2.1 hut)⟩)]
  rw [launchTerm_eq, launchTerm_eq, hpre, hsuf]

omit [NeZero L] in
/-- Step 2 of 2b: Mecke for the ordinary steps at one tag of the box. -/
theorem launch_insertion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} (h : MarkedClocks α P N M)
    (y : ℤ) (b : ℝ) (t : Time) {i : ℤ} (e : Bool) (hd : d ≤ i) (hi : i < d+L-1) :
    let X := fun ω => fieldOf (N ω) (M ω)
    (∫⁻ ω, ∑ k ∈ Finset.range (X ω (i,e) t),
        ENNReal.ofReal (launchTerm d L y b (N ω) (M ω) t (point (X ω) (i,e) t k) i e) ∂P) =
      (intensity α e : ℝ≥0∞) * ∫⁻ s in Ioc (0:ℝ) (t:ℝ), ∫⁻ ω,
        launchTest d L y b t i e (insertAt (i,e) s.toNNReal (X ω), s.toNNReal) ∂P := by
  intro X
  have eq := (insertion α _ P N M h (i,e) t).2 _ (launchTest_meas d L y b t i e)
  rw [← eq]
  refine lintegral_congr_ae ?_
  filter_upwards [regular_ae h.1] with ω hn
  exact Finset.sum_congr rfl fun k hk =>
    (launchTest_eq d L hn (M ω) y b t e hd hi (Finset.mem_range.mp hk)).symm

end Competition

end TetrominoDeposition.Cell

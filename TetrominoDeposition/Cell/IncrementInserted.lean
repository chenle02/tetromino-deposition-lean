/-
Le Chen. The test at an inserted launch: the added launch is read neither in the strict prefix
nor in the strict suffix. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementTest
public import TetrominoDeposition.Cell.ElapsedRings

@[expose] public section
noncomputable section

open Function Set Filter

open scoped Topology

namespace TetrominoDeposition.Cell

open Graphical

/-! ### One more launch in a regular family of counts -/

/-- One more launch at site i, counted from time u on. -/
def addLaunch (i : ℤ) (u : Time) (n : Counts) : Counts :=
  fun j t => n j t + if i = j ∧ u ≤ t then 1 else 0

lemma step_left (c : Prop) [Decidable c] (u t : Time) :
    Tendsto (fun r : Time => if c ∧ u ≤ r then 1 else 0) (𝓝[<] t)
      (𝓝 (if c ∧ u < t then 1 else 0)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases h : u < t
  · filter_upwards [Ioo_mem_nhdsLT h] with r hr
    simp [h, hr.1.le]
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have : ¬ u ≤ r := fun hc => h (hc.trans_lt hr)
    simp [h, this]

lemma step_right (c : Prop) [Decidable c] (u t : Time) :
    Tendsto (fun r : Time => if c ∧ u ≤ r then 1 else 0) (𝓝[>] t)
      (𝓝 (if c ∧ u ≤ t then 1 else 0)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases h : u ≤ t
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have : u ≤ r := h.trans (le_of_lt hr)
    simp [h, this]
  · filter_upwards [Ioo_mem_nhdsGT (not_le.mp h)] with r hr
    simp [h, not_le.mpr hr.2]

variable {n : Counts} {u v : Time} {i j : ℤ}

lemma add_left (hn : regular n) (i j : ℤ) (u : Time) (hv : 0 < v) :
    leftLim (addLaunch i u n j) v = leftLim (n j) v + if i = j ∧ u < v then 1 else 0 := by
  have := nhdsLT_neBot_of_exists_lt ⟨0,hv⟩
  exact leftLim_eq_of_tendsto (((hn j).2.1.tendsto_leftLim v).add (step_left _ u v))

lemma still_left (hn : regular n) (hv : 0 < v) (hq : ¬ ring n j v) : leftLim (n j) v = n j v :=
  le_antisymm ((hn j).2.1.leftLim_le le_rfl) (not_lt.mp fun h => hq ⟨hv, h⟩)

lemma add_ring (hn : regular n) (hv : 0 < v) :
    ring (addLaunch i u n) j v ↔ ring n j v ∨ (i = j ∧ u = v) := by
  unfold ring
  rw [add_left hn i j u hv, and_iff_right hv, and_iff_right hv, addLaunch]
  have hm : leftLim (n j) v ≤ n j v := (hn j).2.1.leftLim_le le_rfl
  by_cases hi : i = j
  · rcases lt_trichotomy u v with h | h | h
    · simp [hi, h, h.le, h.ne]
    · subst h
      refine iff_of_true ?_ (Or.inr ⟨hi, rfl⟩)
      simp only [hi, true_and, le_refl, ite_true, lt_irrefl, ite_false]
      omega
    · simp [hi, h.not_gt, h.not_ge, h.ne']
  · simp [hi]

lemma add_regular (hn : regular n) (hu : 0 < u) (hq : ∀ j, ¬ ring n j u) (i : ℤ) :
    regular (addLaunch i u n) := by
  intro j
  obtain ⟨h0, hm, hc, hf, hj⟩ := hn j
  refine ⟨by simp [addLaunch, h0, hu.ne'], ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s t hst
    refine add_le_add (hm hst) ?_
    by_cases h : i = j ∧ u ≤ s
    · simp [h.1, h.2, h.2.trans hst]
    · simp [h]
  · intro t
    exact (hc.isRightContinuous t).tendsto.add (step_right _ u t)
  · intro t
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨0, by simp⟩
    · exact ⟨_, (hm.tendsto_leftLim t).add (step_left _ u t)⟩
  · intro T
    refine ((hf T).union (finite_singleton u)).subset ?_
    rintro t ⟨ht, hr⟩
    rcases (add_ring hn hr.1).mp hr with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h.2.symm
  · intro t hr
    rcases (add_ring hn hr.1).mp hr with h | ⟨rfl, rfl⟩
    · have hne : u ≠ t := fun e => hq j (e ▸ h)
      have hs : ∀ l : ℤ, (i = l ∧ u ≤ t) ↔ (i = l ∧ u < t) := fun l =>
        and_congr_right fun _ => ⟨fun g => lt_of_le_of_ne g hne, le_of_lt⟩
      obtain ⟨h1, h2⟩ := hj t h
      constructor
      · rw [add_left hn i j u hr.1, addLaunch, h1]
        simp only [hs]
        omega
      · intro l hl
        rw [add_left hn i l u hr.1, addLaunch, h2 l hl]
        simp only [hs]
    · constructor
      · rw [add_left hn i i u hr.1, addLaunch, still_left hn hr.1 (hq i)]
        simp
      · intro l hl
        rw [add_left hn i l u hr.1, addLaunch, still_left hn hr.1 (hq l)]
        simp [Ne.symm hl]

namespace Competition

variable {x x' : ClockField} {t : Time} {w w' : Set Time}

/-! ### Fields with regular streams, and their timed launches -/

/-- Both marked streams and their sum are regular. -/
def Clean (x : ClockField) : Prop :=
  regular (countsOf x) ∧ ∀ e, regular (fun i => x (i,e))

lemma clean_field (hn : regular n) (B : Bits) : Clean (fieldOf n B) :=
  ⟨by rw [countsOf_field hn]; exact hn, fun e => ((decomposition n hn B).2 e).1⟩

lemma Clean.left (h : Clean x) (i : ℤ) (hv : 0 < v) :
    leftLim (countsOf x i) v = leftLim (x (i,true)) v + leftLim (x (i,false)) v := by
  have := nhdsLT_neBot_of_exists_lt ⟨0,hv⟩
  exact leftLim_eq_of_tendsto
    (((h.2 true i).2.1.tendsto_leftLim v).add ((h.2 false i).2.1.tendsto_leftLim v))

/-- A launch of the sum is a launch of exactly one stream. -/
lemma Clean.split (h : Clean x) (i : ℤ) (v : Time) :
    (ring (countsOf x) i v ↔ ∃ e, ring (fun j => x (j,e)) i v) ∧
      ∀ e e', ring (fun j => x (j,e)) i v → ring (fun j => x (j,e')) i v → e = e' := by
  by_cases hv : 0 < v
  · have hl := h.left i hv
    have a : leftLim (x (i,true)) v ≤ x (i,true) v := (h.2 true i).2.1.leftLim_le (le_refl v)
    have b : leftLim (x (i,false)) v ≤ x (i,false) v := (h.2 false i).2.1.leftLim_le (le_refl v)
    have hs : countsOf x i v = x (i,true) v + x (i,false) v := rfl
    have hr : ring (countsOf x) i v ↔
        ring (fun j => x (j,true)) i v ∨ ring (fun j => x (j,false)) i v := by
      change (0 < v ∧ leftLim (countsOf x i) v < countsOf x i v) ↔
        (0 < v ∧ leftLim (x (i,true)) v < x (i,true) v) ∨
          (0 < v ∧ leftLim (x (i,false)) v < x (i,false) v)
      simp only [hv, true_and]
      rw [hl, hs]
      omega
    refine ⟨by rw [hr, Bool.exists_bool, or_comm], ?_⟩
    have hno : ¬ (ring (fun j => x (j,true)) i v ∧ ring (fun j => x (j,false)) i v) := by
      rintro ⟨p, q⟩
      have h1 := ((h.1 i).2.2.2.2 v (hr.mpr (Or.inl p))).1
      have p2 : leftLim (x (i,true)) v < x (i,true) v := p.2
      have q2 : leftLim (x (i,false)) v < x (i,false) v := q.2
      rw [hl, hs] at h1
      omega
    intro e e' p q
    cases e <;> cases e'
    · rfl
    · exact (hno ⟨q, p⟩).elim
    · exact (hno ⟨p, q⟩).elim
    · rfl
  · exact ⟨⟨fun g => absurd g.1 hv, fun ⟨_, g⟩ => absurd g.1 hv⟩, fun _ _ g => absurd g.1 hv⟩

/-- The launches of x at box sites and times in w, latest first. -/
def TimedList (Λ : Finset ℤ) (x : ClockField) (w : Set Time) (Q : List (Letter × Time)) : Prop :=
  Q.Pairwise (fun a b => b.2 < a.2) ∧
    ∀ q, q ∈ Q ↔ q.1.1 ∈ Λ ∧ q.2 ∈ w ∧ ring (fun j => x (j,q.1.2)) q.1.1 q.2

variable {Λ : Finset ℤ} {Q Q' : List (Letter × Time)}

lemma timed_same (g : TimedList Λ x w Q) (g' : TimedList Λ x' w' Q')
    (h : ∀ i e v, (v ∈ w ∧ ring (fun j => x (j,e)) i v) ↔
      (v ∈ w' ∧ ring (fun j => x' (j,e)) i v)) : Q = Q' := by
  let R := fun a b : Letter × Time => b.2 < a.2
  have : Std.Irrefl R := ⟨fun a => lt_irrefl a.2⟩
  have : Std.Antisymm R := ⟨fun _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim⟩
  refine List.Pairwise.eq_of_mem_iff (r := R) g.1 g'.1 fun q => ?_
  rw [g.2, g'.2, h]

lemma TimedList.filter (g : TimedList Λ x w Q) (p : Time → Prop) [DecidablePred p] :
    TimedList Λ x {v | v ∈ w ∧ p v} (Q.filter fun q => decide (p q.2)) := by
  refine ⟨g.1.sublist List.filter_sublist, fun q => ?_⟩
  rw [List.mem_filter, g.2, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, ⟨b, d⟩, c⟩
  · rintro ⟨a, ⟨b, d⟩, c⟩; exact ⟨⟨a, b, c⟩, d⟩

variable (d : ℤ) (L : ℕ)

/-- The counted keys with their marks and times. -/
def keysTimed (x : ClockField) (t : Time) : List (Letter × Time) :=
  (keysOf d L x t).map fun z => ((z.1, bitsOf x t z), keyStamp x t z)

lemma Clean.bits (h : Clean x) {z : Key} (hz : z.2 < countsOf x z.1 t) :
    ring (fun j => x (j, bitsOf x t z)) z.1 (keyStamp x t z) := by
  obtain ⟨hr, _⟩ := arrival_spec h.1 hz
  obtain ⟨e, he⟩ := (h.split _ _).1.mp hr
  change ring (fun j => x (j,e)) z.1 (keyStamp x t z) at he
  have ht : keyStamp x t z ≤ t := arrival_horizon _ _ _ _
  have hm : x ∈ markSet t z ↔ ring (fun j => x (j,true)) z.1 (keyStamp x t z) := by
    constructor
    · rintro ⟨k, hk, hp⟩
      rw [← hp]
      exact (arrival_spec (h.2 true) hk).1
    · intro g
      exact ⟨_, arrival_of_ring (h.2 true) g ht⟩
  by_cases hx : x ∈ markSet t z
  · have : bitsOf x t z = true := by simp [bitsOf, hx]
    rw [this]; exact hm.mp hx
  · have : bitsOf x t z = false := by simp [bitsOf, hx]
    rw [this]
    cases e with
    | true => exact absurd (hm.mpr he) hx
    | false => exact he

lemma keys_timed (h : Clean x) (t : Time) :
    TimedList (Finset.Ico d (d+L)) x (Ioc 0 t) (keysTimed d L x t) := by
  obtain ⟨J, g, _⟩ := schedule_exists h.1 0 t (Finset.Ico d (d+L))
  have hs : SortedKeys d L x t J := by
    refine ⟨?_, g.2.imp fun h => (ne_of_lt h).symm ∘ congrArg (keyStamp x t), g.2⟩
    ext z; rw [List.mem_toFinset, g.1 z, activeOf, mem_activeSlots]
  rw [keysTimed, keysOf_eq d L hs]
  refine ⟨List.pairwise_map.mpr g.2, ?_⟩
  rintro ⟨⟨i, e⟩, v⟩
  simp only [List.mem_map]
  constructor
  · rintro ⟨z, hz, he⟩
    cases he
    exact ⟨((g.1 z).mp hz).1, (g.valid h.1 hz).1, h.bits ((g.1 z).mp hz).2.2⟩
  · rintro ⟨hi, hv, hr⟩
    have hc := (h.split i v).1.mpr ⟨e, hr⟩
    obtain ⟨h1, h2⟩ := arrival_of_ring h.1 hc hv.2
    have hb := h.bits (z := (i, leftLim (countsOf x i) v)) h1
    have h2' : keyStamp x t (i, leftLim (countsOf x i) v) = v := h2
    rw [h2'] at hb
    refine ⟨(i, leftLim (countsOf x i) v),
      (g.1 _).mpr ⟨hi, by rw [(h.1 i).1]; exact Nat.zero_le _, h1⟩, ?_⟩
    rw [h2', (h.split i v).2 _ _ hb hr]

/-- The word of a timed list. -/
def wordOf (Q : List (Letter × Time)) : List Launch := Q.map fun q => dec d L q.1

lemma test_words (y : ℤ) (b : ℝ) (t : Time) (i : ℤ) (e : Bool) (x : ClockField) (u : Time) :
    launchTest d L y b t i e (x, u) = ENNReal.ofReal (wordTerm d L y b
      (wordOf d L ((keysTimed d L x t).filter fun q => decide (u < q.2)))
      (wordOf d L ((keysTimed d L x t).filter fun q => decide (q.2 < u))) i e) := by
  simp only [launchTest, readData, launchData, wordOf, keysTimed, List.filter_map, List.map_map]
  rfl

/-! ### Insertion -/

lemma insert_counts (i : ℤ) (e : Bool) (u : Time) (x : ClockField) :
    countsOf (insertAt (i,e) u x) = addLaunch i u (countsOf x) := by
  funext j s
  cases e <;> simp [countsOf, insertAt, addLaunch] <;> ring

lemma insert_stream (i : ℤ) (e e' : Bool) (u : Time) (x : ClockField) :
    (fun j => insertAt (i,e) u x (j,e')) =
      if e = e' then addLaunch i u (fun j => x (j,e')) else fun j => x (j,e') := by
  by_cases h : e = e'
  · subst h; funext j s; simp [insertAt, addLaunch]
  · funext j s; simp [insertAt, h]

lemma insert_clean (h : Clean x) (hu : 0 < u) (hq : ∀ j, ¬ ring (countsOf x) j u)
    (i : ℤ) (e : Bool) : Clean (insertAt (i,e) u x) ∧
      ∀ j e' v, v ≠ u → (ring (fun l => insertAt (i,e) u x (l,e')) j v ↔
        ring (fun l => x (l,e')) j v) := by
  have hs : ∀ e' j, ¬ ring (fun l => x (l,e')) j u := fun e' j g =>
    hq j ((h.split j u).1.mpr ⟨e', g⟩)
  refine ⟨⟨by rw [insert_counts]; exact add_regular h.1 hu hq i, fun e' => ?_⟩, ?_⟩
  · rw [insert_stream]
    split_ifs
    · exact add_regular (h.2 e') hu (hs e') i
    · exact h.2 e'
  · intro j e' v hv
    rw [insert_stream]
    split_ifs
    · by_cases h0 : 0 < v
      · rw [add_ring (h.2 e') h0]
        simp [hv.symm]
      · exact ⟨fun g => absurd g.1 h0, fun g => absurd g.1 h0⟩
    · rfl

/-- The test does not read the launch added at its own time. -/
theorem test_insert (h : Clean x) (hu : 0 < u) (hq : ∀ j, ¬ ring (countsOf x) j u)
    (y : ℤ) (b : ℝ) (t : Time) (i : ℤ) (e : Bool) :
    launchTest d L y b t i e (insertAt (i,e) u x, u) = launchTest d L y b t i e (x, u) := by
  obtain ⟨hc, hr⟩ := insert_clean h hu hq i e
  have g := keys_timed d L h t
  have g' := keys_timed d L hc t
  rw [test_words, test_words,
    timed_same (g'.filter fun v => u < v) (g.filter fun v => u < v) fun j e' v =>
      and_congr_right fun hv => hr j e' v hv.2.ne',
    timed_same (g'.filter fun v => v < u) (g.filter fun v => v < u) fun j e' v =>
      and_congr_right fun hv => hr j e' v hv.2.ne]

end Competition

end TetrominoDeposition.Cell

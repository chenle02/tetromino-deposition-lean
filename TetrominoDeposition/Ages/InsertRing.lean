/-
Le Chen. One extra launch on the marked line: its counts and marks, the rings, regularity, and
the two colour streams it produces. Book, Chapter 14 ("an extra point"). Part of the proof of
KernelSupply (Ages/InputTarget.lean).
-/
module

public import TetrominoDeposition.Ages.KernelReader

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter Topology
open scoped NNReal

namespace TetrominoDeposition.Ages.Insert

open Graphical Cell

/-- One extra ring at site z and time u, counted from u on. -/
def addRing (z : ℤ) (u : Time) (n : Counts) : Counts :=
  fun i t => n i t + if i = z ∧ u ≤ t then 1 else 0

/-- The mark e enters at index m of site z; later marks there move up by one. -/
def addBit (z : ℤ) (m : ℕ) (e : Bool) (b : Bits) : Bits :=
  fun p => if p.1 = z then
    (if p.2 < m then b p else if p.2 = m then e else b (p.1, p.2 - 1)) else b p

variable {n : Counts} {z : ℤ} {u : Time}

lemma step_cadlag (P : Prop) [Decidable P] (u : Time) :
    IsCadlag (fun t : Time => if P ∧ u ≤ t then (1:ℕ) else 0) := by
  by_cases hP : P
  · simp only [hP, true_and]
    refine ⟨fun a => ?_, fun x => ?_⟩
    · by_cases ha : u ≤ a
      · refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : a < t)
        simp [ha, ha.trans ht.le]
      · rw [not_le] at ha
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [Ioo_mem_nhdsGT ha] with t ht
        simp [not_le.mpr ht.2, not_le.mpr ha]
    · by_cases hx : u < x
      · refine ⟨1, tendsto_nhds_of_eventually_eq ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hx] with t ht
        simp [ht.1.le]
      · rw [not_lt] at hx
        refine ⟨0, tendsto_nhds_of_eventually_eq ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t (ht : t < x)
        simp [not_le.mpr (ht.trans_le hx)]
  · simp only [hP, false_and, ite_false]
    exact IsCadlag.const

lemma left_quiet (hn : regular n) {i : ℤ} {t : Time} (ht : 0 < t) (hr : ¬ring n i t) :
    leftLim (n i) t = n i t :=
  le_antisymm ((hn i).2.1.leftLim_le le_rfl) (not_lt.mp fun h => hr ⟨ht, h⟩)

lemma left_add (hn : regular n) {i : ℤ} {t : Time} (ht : 0 < t) :
    leftLim (addRing z u n i) t = leftLim (n i) t + if i = z ∧ u < t then 1 else 0 := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  apply leftLim_eq_of_tendsto
  refine ((hn i).2.1.tendsto_leftLim t).add (tendsto_nhds_of_eventually_eq ?_)
  by_cases h : i = z ∧ u < t
  · filter_upwards [Ioo_mem_nhdsLT h.2] with v hv
    simp [h.1, hv.1.le, h.2]
  · filter_upwards [self_mem_nhdsWithin] with v (hv : v < t)
    have h' : ¬(i = z ∧ u ≤ v) := fun h' => h ⟨h'.1, lt_of_le_of_lt h'.2 hv⟩
    simp only [h', h, ite_false]

lemma ite_lt_le {t : Time} (hne : t ≠ u) (i : ℤ) :
    (if i = z ∧ u < t then 1 else 0 : ℕ) = if i = z ∧ u ≤ t then 1 else 0 := by
  have : u < t ↔ u ≤ t := ⟨le_of_lt, fun h => lt_of_le_of_ne h hne.symm⟩
  simp only [this]

lemma ring_add (hn : regular n) (hu : 0 < u) (hq : ∀ a, ¬ring n a u) {a : ℤ} {t : Time} :
    ring (addRing z u n) a t ↔ ring n a t ∨ (a = z ∧ t = u) := by
  by_cases ht : 0 < t
  · have hl := left_add (z := z) (u := u) hn (i := a) ht
    unfold ring
    rw [hl]
    simp only [addRing]
    by_cases hat : a = z ∧ t = u
    · obtain ⟨rfl, rfl⟩ := hat
      have h0 := left_quiet hn ht (hq a)
      simp [h0, ht]
    · have hc : (if a = z ∧ u < t then 1 else 0 : ℕ) = if a = z ∧ u ≤ t then 1 else 0 := by
        by_cases ha : a = z
        · exact ite_lt_le (fun h => hat ⟨ha, h⟩) a
        · simp [ha]
      rw [hc]
      simp only [hat, or_false]
      split_ifs <;> simp [ht]
  · have h0 : t = 0 := le_antisymm (not_lt.mp ht) bot_le
    subst h0
    simp [ring, hu.ne]

lemma regular_add (hn : regular n) (hu : 0 < u) (hq : ∀ a, ¬ring n a u) :
    regular (addRing z u n) := by
  intro a
  obtain ⟨h0, hm, hc, hf, hj⟩ := hn a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [addRing, h0, not_le.mpr hu]
  · intro s t hst
    have := hm hst
    simp only [addRing]
    by_cases h1 : a = z ∧ u ≤ s
    · have h2 : a = z ∧ u ≤ t := ⟨h1.1, h1.2.trans hst⟩
      rw [ite_eq_left h1, ite_eq_left h2]
      omega
    · rw [ite_eq_right h1]
      split_ifs <;> omega
  · exact IsCadlag.continuous_comp₂ (φ := fun p q : ℕ => p + q) hc (step_cadlag _ u)
      continuous_add
  · intro T
    refine ((hf T).union (finite_singleton u)).subset fun t ht => ?_
    rcases (ring_add hn hu hq).mp ht.2 with h | h
    · exact Or.inl ⟨ht.1, h⟩
    · exact Or.inr h.2
  · intro t ht
    rcases (ring_add hn hu hq).mp ht with hr | ⟨rfl, rfl⟩
    · have hne : t ≠ u := fun h => hq a (h ▸ hr)
      obtain ⟨h1, h2⟩ := hj t hr
      refine ⟨?_, fun a' ha' => ?_⟩
      · rw [left_add hn hr.1, ite_lt_le hne a]
        simp only [addRing]
        omega
      · rw [left_add hn hr.1, ite_lt_le hne a']
        simp only [addRing]
        rw [h2 a' ha']
    · have hl := left_quiet hn hu (hq a)
      refine ⟨?_, fun a' ha' => ?_⟩
      · rw [left_add hn hu]
        simp [addRing, hl]
      · rw [left_add hn hu]
        simp [addRing, ha', left_quiet hn hu (hq a')]

lemma bit_at (hn : regular n) (hu : 0 < u) (hq : ∀ a, ¬ring n a u) (e : Bool) (b : Bits) :
    addBit z (n z u) e b (z, leftLim (addRing z u n z) u) = e := by
  rw [left_add hn hu]
  simp [addBit, left_quiet hn hu (hq z)]

lemma bit_ring (hn : regular n) (hq : ∀ a, ¬ring n a u) (e : Bool) (b : Bits)
    {a : ℤ} {t : Time} (hr : ring n a t) :
    addBit z (n z u) e b (a, leftLim (addRing z u n a) t) = b (a, leftLim (n a) t) := by
  have hne : t ≠ u := fun h => hq a (h ▸ hr)
  rw [left_add hn hr.1]
  by_cases ha : a = z
  · subst ha
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : leftLim (n a) t < n a u := lt_of_lt_of_le hr.2 ((hn a).2.1 h.le)
      simp [addBit, not_lt.mpr h.le, h1]
    · have h1 : n a u ≤ leftLim (n a) t := (hn a).2.1.le_leftLim h
      have h2 : ¬ (leftLim (n a) t + 1 < n a u) := by omega
      have h3 : leftLim (n a) t + 1 ≠ n a u := by omega
      simp [addBit, h, h2, h3]
  · simp [addBit, ha]

lemma tally_zero (e : Bool) (b : ℕ → Bool) : tally e b 0 = 0 := by
  cases e <;> simp [tally, Cell.pick, splitCount, hits]

lemma tally_below (e e' : Bool) (b : Bits) (m : ℕ) {k : ℕ} (hk : k ≤ m) :
    tally e' (fun j => addBit z m e b (z,j)) k = tally e' (fun j => b (z,j)) k := by
  induction k with
  | zero => rw [tally_zero, tally_zero]
  | succ k ih =>
    rw [tally_step, tally_step, ih (by omega)]
    have : k < m := by omega
    simp [addBit, this]

lemma tally_above (e e' : Bool) (b : Bits) (m j : ℕ) :
    tally e' (fun k => addBit z m e b (z,k)) (m + j + 1) =
      tally e' (fun k => b (z,k)) (m + j) + if e = e' then 1 else 0 := by
  induction j with
  | zero =>
    rw [add_zero, tally_step, tally_below e e' b m le_rfl]
    simp [addBit]
  | succ j ih =>
    rw [show m + (j+1) + 1 = (m + j + 1) + 1 by omega, tally_step, ih,
      show m + (j+1) = (m+j) + 1 by omega, tally_step]
    have h1 : ¬ (m + j + 1 < m) := by omega
    have h2 : m + j + 1 ≠ m := by omega
    simp only [addBit, h1, h2, ite_true, ite_false, Nat.add_sub_cancel]
    omega

lemma stream_add (hn : regular n) (e e' : Bool) (b : Bits) (y : ℤ) (v : Time) :
    stream e' (addRing z u n) (addBit z (n z u) e b) y v =
      stream e' n b y v + if (z,e) = (y,e') ∧ u ≤ v then 1 else 0 := by
  rw [stream_repr, stream_repr]
  simp only [comp_apply, addRing]
  by_cases hy : y = z
  · subst hy
    by_cases hv : u ≤ v
    · obtain ⟨j, hj⟩ : ∃ j, n y v = n y u + j :=
        ⟨n y v - n y u, by have := (hn y).2.1 hv; omega⟩
      simp only [hv, and_true, ite_true]
      rw [hj, tally_above]
      simp [Prod.ext_iff]
    · simp only [hv, and_false, ite_false, add_zero]
      exact tally_below e e' b _ ((hn y).2.1 (not_le.mp hv).le)
  · have h' : ¬((z, e) = (y, e') ∧ u ≤ v) := fun h => hy (congrArg Prod.fst h.1).symm
    simp only [hy, false_and, ite_false, add_zero, h']
    congr 1
    funext k
    simp [addBit, hy]

lemma stream_zero (hn : regular n) (e : Bool) (b : Bits) (y : ℤ) : stream e n b y 0 = 0 := by
  rw [stream_repr, comp_apply, (hn y).1, tally_zero]

/-- The field of a regular sample tracks it from time zero. -/
lemma tracks_field (hn : regular n) (b : Bits) (T : Time) (W : ℝ) :
    Diagram.Confined.Tracks (fieldOf n b) n b 0 T 0 W := by
  intro y _ e' v _
  simp [fieldOf, elapsed, stream_zero hn]

/-- After inserting one launch, the field tracks the counts with one extra ring. -/
lemma tracks_add (hn : regular n) (hu : 0 < u) (hq : ∀ a, ¬ring n a u) (e : Bool) (b : Bits)
    (T : Time) (W : ℝ) :
    Diagram.Confined.Tracks (insertAt (z,e) u (fieldOf n b)) (addRing z u n)
      (addBit z (n z u) e b) 0 T 0 W := by
  intro y _ e' v _
  simp only [insertAt, fieldOf, elapsed, zero_add, add_zero]
  rw [stream_add hn, stream_zero (regular_add hn hu hq), Nat.sub_zero]

end TetrominoDeposition.Ages.Insert

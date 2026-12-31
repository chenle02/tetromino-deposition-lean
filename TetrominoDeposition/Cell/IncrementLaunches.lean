/-
Le Chen. The box word as timed launches: each ordinary step of the telescoped gain is a
function of the clocks and of the launch time alone, read on the strict prefix and the strict
suffix of that launch. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementHole
public import TetrominoDeposition.Cell.PhysicalSchedule
public import TetrominoDeposition.Cell.BoxSchedule

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {n : Counts} {B : Bits} {Λ : Finset ℤ} {s t u : Time} {z : Key} {J : List Key}

/-! ### Arrival times and sorted lists -/

/-- A launch counted by time u keeps its arrival time at a later horizon. -/
lemma stamp_horizon (hn : regular n) (hz : z.2 < n z.1 u) (hut : u ≤ t) :
    stamp n u z = stamp n t z := by
  obtain ⟨hr, hl⟩ := arrival_spec hn hz
  have hv : arrival n z.1 u z.2 ≤ t := (arrival_horizon _ _ _ _).trans hut
  have := (arrival_of_ring hn hr hv).2
  rw [hl] at this
  exact this.symm

/-- A launch before the horizon is after u exactly when it is not counted by u. -/
lemma stamp_gt_iff (hn : regular n) (hz : z.2 < n z.1 t) :
    u < stamp n t z ↔ n z.1 u ≤ z.2 := by
  constructor
  · intro h
    by_contra hc
    exact (arrival_le (hn z.1).2.1 (not_le.mp hc)).not_gt h
  · exact before_arrival hn hz

lemma mem_take_sorted {α : Type*} (f : α → Time) {l : List α}
    (hl : l.Pairwise fun a b => f b < f a) (m : ℕ) (hm : m < l.length) (x : α) :
    x ∈ l.take m ↔ x ∈ l ∧ f l[m] < f x := by
  rw [List.pairwise_iff_getElem] at hl
  constructor
  · intro hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take]
    have hjm : j < m := by simp at hj; omega
    exact ⟨List.getElem_mem _, hl j m (by omega) hm hjm⟩
  · rintro ⟨hx, hlt⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hjm : j < m := by
      by_contra hc
      rcases (not_lt.mp hc).lt_or_eq with h | h
      · exact (hl m j hm hj h).not_gt hlt
      · subst h; exact lt_irrefl _ hlt
    exact List.mem_iff_getElem.mpr ⟨j, by simp; omega, by rw [List.getElem_take]⟩

lemma mem_drop_sorted {α : Type*} (f : α → Time) {l : List α}
    (hl : l.Pairwise fun a b => f b < f a) (m : ℕ) (hm : m < l.length) (x : α) :
    x ∈ l.drop m ↔ x ∈ l ∧ f x ≤ f l[m] := by
  rw [List.pairwise_iff_getElem] at hl
  constructor
  · intro hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_drop]
    refine ⟨List.getElem_mem _, ?_⟩
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp
    · exact (hl m (m+j) hm (by simp at hj; omega) (by omega)).le
  · rintro ⟨hx, hle⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hmj : m ≤ j := by
      by_contra hc
      exact (hl j m hj hm (not_le.mp hc)).not_ge hle
    refine List.mem_iff_getElem.mpr ⟨j - m, by simp; omega, ?_⟩
    rw [List.getElem_drop]
    congr 1
    omega

/-! ### Schedules before and after a launch -/

/-- The launches after the m-th one are the schedule on (u, t]. -/
lemma schedule.take (g : schedule n Λ 0 t J) (hn : regular n) (m : ℕ) (hm : m < J.length) :
    schedule n Λ (stamp n t J[m]) t (J.take m) := by
  refine ⟨fun x => ?_, g.2.sublist (List.take_sublist _ _)⟩
  rw [mem_take_sorted (stamp n t) g.2 m hm, g.1 x]
  constructor
  · rintro ⟨⟨hΛ, -, hx⟩, hlt⟩
    exact ⟨hΛ, (stamp_gt_iff hn hx).mp hlt, hx⟩
  · rintro ⟨hΛ, hu, hx⟩
    exact ⟨⟨hΛ, (by rw [(hn x.1).1]; exact Nat.zero_le _), hx⟩, (stamp_gt_iff hn hx).mpr hu⟩

/-- The m-th launch and the earlier ones are the schedule on (0, u]. -/
lemma schedule.drop (g : schedule n Λ 0 t J) (hn : regular n) (m : ℕ) (hm : m < J.length) :
    schedule n Λ 0 (stamp n t J[m]) (J.drop m) := by
  set u := stamp n t J[m]
  have hut : u ≤ t := arrival_horizon _ _ _ _
  have hmem : ∀ x, x ∈ J.drop m ↔ x.1 ∈ Λ ∧ n x.1 0 ≤ x.2 ∧ x.2 < n x.1 u := by
    intro x
    rw [mem_drop_sorted (stamp n t) g.2 m hm, g.1 x]
    constructor
    · rintro ⟨⟨hΛ, h0, hx⟩, hle⟩
      exact ⟨hΛ, h0, not_le.mp fun h => (not_lt.mpr hle) ((stamp_gt_iff hn hx).mpr h)⟩
    · rintro ⟨hΛ, h0, hx⟩
      have hxt : x.2 < n x.1 t := hx.trans_le ((hn x.1).2.1 hut)
      exact ⟨⟨hΛ, h0, hxt⟩, not_lt.mp fun h => (not_le.mpr hx) ((stamp_gt_iff hn hxt).mp h)⟩
  refine ⟨hmem, ?_⟩
  refine (g.2.sublist (List.drop_sublist _ _)).imp_of_mem fun {a b} ha hb h => ?_
  rw [stamp_horizon hn ((hmem a).mp ha).2.2 hut, stamp_horizon hn ((hmem b).mp hb).2.2 hut]
  exact h

/-! ### The box word from the clocks -/

variable (d : ℤ) (L : ℕ) [NeZero L]

/-- Give the rightmost site of the box the role of the extra clock. -/
def dec (l : Letter) : Launch := (if l.1 < d+L-1 then some l.1 else none, l.2)

open scoped Classical in
/-- The launches of the box on (s, t], latest first; empty if no schedule. -/
def boxSched (n : Counts) (s t : Time) : List Key :=
  if h : ∃ J, schedule n (Finset.Ico d (d+L)) s t J then h.choose else []

omit [NeZero L] in
lemma boxSched_spec (hn : regular n) (s t : Time) :
    schedule n (Finset.Ico d (d+L)) s t (boxSched d L n s t) := by
  have h : ∃ J, schedule n (Finset.Ico d (d+L)) s t J := (schedule_exists hn s t _).exists
  rw [boxSched, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

omit [NeZero L] in
lemma boxSched_eq (hn : regular n) (g : schedule n (Finset.Ico d (d+L)) s t J) :
    boxSched d L n s t = J :=
  (boxSched_spec d L hn s t).unique g

/-- The box word on (s, t]. -/
def boxWord (n : Counts) (B : Bits) (s t : Time) : List Launch :=
  (letters B (boxSched d L n s t)).map (dec d L)

/-- The box word strictly before time u: drop the latest launch of (0, u],
which is the launch at u whenever there is one. -/
def boxBefore (n : Counts) (B : Bits) (u : Time) : List Launch :=
  (letters B (boxSched d L n 0 u).tail).map (dec d L)

lemma supplied_eq (n : Counts) (B : Bits) (t : Time) :
    supplied d L n B t = (raw d L n B t).map (dec d L) := by
  simp only [supplied, raw, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [comp_apply, decode, locateLabel, dec]
  congr 1
  have key : (d + (x.1.val : ℤ) < d + (L : ℤ) - 1) ↔ (x.1.val + 1 < L) := by omega
  by_cases h : x.1.val + 1 < L
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    exact (ite_eq_left_of_eq_true _ _ (eq_true (key.mpr h))).symm
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact (ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (key.mp h')))).symm

/-- The word of `boxGain` is the box word on (0, t]. -/
lemma supplied_boxWord (hn : regular n) (B : Bits) (t : Time) :
    supplied d L n B t = boxWord d L n B 0 t := by
  obtain ⟨J, g, hJ⟩ := raw_schedule hn d L B t
  rw [supplied_eq, ← hJ, boxWord, boxSched_eq d L hn g]

/-- The ordinary step at a launch at time u, site i and mark e, read from
the clocks: the race on the launches after u, the launch itself, then the
enlarged letters of the launches before u. -/
def launchTerm (y : ℤ) (b : ℝ) (n : Counts) (B : Bits) (t u : Time) (i : ℤ) (e : Bool) : ℝ :=
  let r := (boxWord d L n B u t).foldl (boxSend d L) (runPair y 0 b)
  holeTerm (score r.original) r.cut i e
    ((moved d L (boxSend d L r (some i, e)) (boxBefore d L n B u)).foldr readRow flat)

/-- Step 1 of 2b: at the m-th launch of the box, if ordinary, the step of
the telescoped gain is `launchTerm` at its time, site and mark. -/
theorem step_launch (hn : regular n) (B : Bits) (t : Time) (y : ℤ) (b : ℝ) (m : ℕ)
    (hm : m < (boxSched d L n 0 t).length)
    (hi : (boxSched d L n 0 t)[m].1 < d+L-1) :
    let J := boxSched d L n 0 t
    let w := supplied d L n B t
    inserted d L (runPair y 0 b) w flat m - inserted d L (runPair y 0 b) w flat (m+1) =
      launchTerm d L y b n B t (stamp n t J[m]) J[m].1 (B J[m]) := by
  intro J w
  have g := boxSched_spec d L hn 0 t
  have hw : w = (letters B J).map (dec d L) := supplied_boxWord d L hn B t
  have hlen : m < w.length := by simpa [hw, letters] using hm
  have hi' : J[m].1 < d+L-1 := hi
  have hwm : w[m] = (some J[m].1, B J[m]) := by
    simp only [hw, List.getElem_map, letters, dec, hi', ite_true]
  -- the launches after and before the m-th one
  have htake : w.take m = boxWord d L n B (stamp n t J[m]) t := by
    rw [hw, boxWord, boxSched_eq d L hn (g.take hn m hm)]
    simp only [letters, List.map_take]
    rfl
  have hdrop : w.drop (m+1) = boxBefore d L n B (stamp n t J[m]) := by
    rw [hw, boxBefore, boxSched_eq d L hn (g.drop hn m hm), List.tail_drop]
    simp only [letters, List.map_drop]
    rfl
  have hs := step_some d L y b w m hlen J[m].1 (by rw [hwm])
  simp only at hs
  rw [hs, launchTerm]
  have hr : raceAt d L (runPair y 0 b) w m =
      (boxWord d L n B (stamp n t J[m]) t).foldl (boxSend d L) (runPair y 0 b) := by
    rw [raceAt, htake]
  have he : w[m].2 = B J[m] := by rw [hwm]
  rw [hr, he]
  congr 1
  rw [restReward, restLetters, moved_drop, raceAt_succ d L _ w m hlen, hwm, hdrop, hr]

end Competition

end TetrominoDeposition.Cell

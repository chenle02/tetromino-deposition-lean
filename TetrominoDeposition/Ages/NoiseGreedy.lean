/-
Le Chen. The greedy path of the noise route. Read from the output, it moves one site towards
the start at the latest sticky arrival of its current site and stays otherwise. Book, Chapter
14 ("Move towards the target at successive E points and stay thereafter"). Part of the proof
of NoiseSupply.
-/
module

public import TetrominoDeposition.Cell.ReachClosure

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ages.Noise

open Graphical Cell

/-- Latest ring of site `a` strictly before `v`, among the rings up to `T`;
zero if there is none. -/
def last (e : Counts) (a : ℤ) (T v : Time) : Time :=
  (Finset.range (e a T)).sup fun i => if arrival e a T i < v then arrival e a T i else 0

/-- Times of the greedy moves read from the output, started at `v`:
`top k` is the time of the `k`-th move, at site `f (k-1)`. -/
def top (e : Counts) (f : ℕ → ℤ) (T v : Time) : ℕ → Time
  | 0 => v
  | k+1 => last e (f k) T (top e f T v k)

/-- Rings of site `a` strictly inside `(lo,hi)`, among those up to `T`. -/
def cnt (s : Counts) (a : ℤ) (T lo hi : Time) : ℕ :=
  ((Finset.range (s a T)).filter fun i => lo < arrival s a T i ∧ arrival s a T i < hi).card

/-- Lower end of the `j`-th piece of a path with `m` moves. -/
def low (e : Counts) (f : ℕ → ℤ) (T v : Time) (m j : ℕ) : Time :=
  if j < m then top e f T v (j+1) else 0

/-- Rings of `s` along the greedy path of `e` with `m` moves. -/
def along (s e : Counts) (f : ℕ → ℤ) (T v : Time) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (m+1), cnt s (f j) T (low e f T v m j) (top e f T v j)

variable {e s : Counts} {f : ℕ → ℤ} {a : ℤ} {T v u : Time} {k m : ℕ}

lemma last_le (e : Counts) (a : ℤ) (T v : Time) : last e a T v ≤ v := by
  refine Finset.sup_le fun i _ => ?_
  split_ifs with h
  · exact h.le
  · exact zero_le

lemma top_succ_le (e : Counts) (f : ℕ → ℤ) (T v : Time) (k : ℕ) :
    top e f T v (k+1) ≤ top e f T v k :=
  last_le _ _ _ _

lemma top_anti (e : Counts) (f : ℕ → ℤ) (T v : Time) : Antitone (top e f T v) :=
  antitone_nat_of_succ_le (top_succ_le e f T v)

lemma top_le_start (e : Counts) (f : ℕ → ℤ) (T v : Time) (k : ℕ) : top e f T v k ≤ v :=
  top_anti e f T v (Nat.zero_le k)

/-- The recursion read from the first move. -/
lemma top_succ' (e : Counts) (f : ℕ → ℤ) (T v : Time) (k : ℕ) :
    top e f T v (k+1) = top e (f ∘ Nat.succ) T (last e (f 0) T v) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change last e (f (k+1)) T (top e f T v (k+1)) = _
    rw [ih]
    rfl

lemma low_le_top (e : Counts) (f : ℕ → ℤ) (T v : Time) (m j : ℕ) :
    low e f T v m j ≤ top e f T v j := by
  unfold low
  split_ifs
  · exact top_succ_le _ _ _ _ _
  · exact zero_le

lemma low_succ (e : Counts) (f : ℕ → ℤ) (T v : Time) (m j : ℕ) :
    low e f T v (m+1) (j+1) = low e (f ∘ Nat.succ) T (last e (f 0) T v) m j := by
  unfold low
  rw [top_succ']
  simp only [Nat.add_lt_add_iff_right]

lemma low_zero (e : Counts) (f : ℕ → ℤ) (T v : Time) (m : ℕ) :
    low e f T v (m+1) 0 = last e (f 0) T v := by
  simp [low, top]

/-- The pieces, read from the first move. -/
lemma along_succ (s e : Counts) (f : ℕ → ℤ) (T v : Time) (m : ℕ) :
    along s e f T v (m+1) = cnt s (f 0) T (last e (f 0) T v) v +
      along s e (f ∘ Nat.succ) T (last e (f 0) T v) m := by
  unfold along
  rw [Finset.sum_range_succ', add_comm, low_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [low_succ, ← top_succ']
  rfl

lemma along_zero (s e : Counts) (f : ℕ → ℤ) (T v : Time) :
    along s e f T v 0 = cnt s (f 0) T 0 v := by
  simp [along, low, top]

/-- A positive latest ring is a ring before `v`. -/
lemma last_spec (he : regular e) (hp : 0 < last e a T v) :
    ring e a (last e a T v) ∧ last e a T v < v ∧ last e a T v ≤ T := by
  have hne : (Finset.range (e a T)).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    simp [last, h] at hp
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup _ hne
    (fun i => if arrival e a T i < v then arrival e a T i else 0)
  change last e a T v = _ at heq
  by_cases hv : arrival e a T i < v
  · rw [ite_eq_left hv] at heq
    rw [heq]
    exact ⟨(arrival_spec he (Finset.mem_range.mp hi)).1, hv, arrival_horizon _ _ _ _⟩
  · rw [ite_eq_right hv] at heq
    exact absurd heq hp.ne'

/-- Every ring before `v` and up to `T` comes no later than the latest. -/
lemma le_last (he : regular e) (hr : ring e a u) (huv : u < v) (huT : u ≤ T) :
    u ≤ last e a T v := by
  obtain ⟨hi, harr⟩ := arrival_of_ring he hr huT
  have hs := Finset.le_sup (f := fun i => if arrival e a T i < v then arrival e a T i else 0)
    (Finset.mem_range.mpr hi)
  simp only [harr, ite_eq_left huv] at hs
  exact hs

/-- No ring of the site lies strictly between the latest ring and `v`. -/
lemma quiet_between (he : regular e) (hv : v ≤ T) (hr : ring e a u)
    (hl : last e a T v < u) (huv : u < v) : False :=
  (le_last he hr huv (huv.le.trans hv)).not_gt hl

lemma cnt_le (s : Counts) (a : ℤ) (T lo hi : Time) : cnt s a T lo hi ≤ s a T :=
  (Finset.card_filter_le _ _).trans (Finset.card_range _).le

/-- `cnt` reads one site only. -/
lemma cnt_site (s : Counts) (a : ℤ) (T lo hi : Time) :
    cnt s a T lo hi = cnt (fun _ => s a) 0 T lo hi := rfl

/-- At fixed ends with no ring at the upper end, `cnt` is the increment. -/
lemma cnt_eq (hs : regular s) (hhi : hi ≤ T) (hq : ¬ ring s a hi) :
    cnt s a T lo hi = s a hi - s a lo := by
  have hm := (hs a).2.1
  have key : ((Finset.range (s a T)).filter
      fun i => lo < arrival s a T i ∧ arrival s a T i < hi) = Finset.Ico (s a lo) (s a hi) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hi', h1, h2⟩
      refine ⟨le_of_not_gt fun h => (arrival_le hm h).not_gt h1, ?_⟩
      exact lt_of_not_ge fun h => (before_arrival hs hi' h).not_gt h2
    · rintro ⟨h1, h2⟩
      have hiT : i < s a T := h2.trans_le (hm hhi)
      refine ⟨hiT, before_arrival hs hiT h1, ?_⟩
      refine lt_of_le_of_ne (arrival_le hm h2) fun heq => hq ?_
      rw [← heq]
      exact (arrival_spec hs hiT).1
  rw [cnt, key, Nat.card_Ico]

section Meas

variable {γ : Type*} [MeasurableSpace γ]

lemma measurable_count_at (a : ℤ) (T : Time) : Measurable fun s : Counts => s a T :=
  (measurable_pi_apply T).comp (measurable_pi_apply a)

lemma measurable_last {g : γ → Counts} {w : γ → Time} (hg : Measurable g) (hw : Measurable w)
    (a : ℤ) (T : Time) : Measurable fun x => last (g x) a T (w x) := by
  let H : γ × ℕ → Time := fun p => (Finset.range p.2).sup fun i =>
    if arrival (g p.1) a T i < w p.1 then arrival (g p.1) a T i else 0
  have hK (K : ℕ) : Measurable fun x => (Finset.range K).sup fun i =>
      if arrival (g x) a T i < w x then arrival (g x) a T i else 0 := by
    induction K with
    | zero => simp
    | succ K ih =>
      simp only [Finset.range_add_one, Finset.sup_insert]
      have ha := (measurable_arrival a T K).comp hg
      exact (Measurable.ite (measurableSet_lt ha hw) ha measurable_const).max ih
  have hH : Measurable H := measurable_from_prod_countable_left fun K => hK K
  have hk : Measurable fun x => (x, g x a T) :=
    measurable_id.prodMk ((measurable_count_at a T).comp hg)
  have he : (fun x => last (g x) a T (w x)) = H ∘ fun x => (x, g x a T) := funext fun _ => rfl
  rw [he]
  exact hH.comp hk

lemma measurable_top {g : γ → Counts} {w : γ → Time} (hg : Measurable g) (hw : Measurable w)
    (f : ℕ → ℤ) (T : Time) (k : ℕ) : Measurable fun x => top (g x) f T (w x) k := by
  induction k with
  | zero => exact hw
  | succ k ih => exact measurable_last hg ih (f k) T

lemma measurable_cnt {g : γ → Counts} {lo hi : γ → Time} (hg : Measurable g)
    (hlo : Measurable lo) (hhi : Measurable hi) (a : ℤ) (T : Time) :
    Measurable fun x => cnt (g x) a T (lo x) (hi x) := by
  let H : γ × ℕ → ℕ := fun p => ((Finset.range p.2).filter
    fun i => lo p.1 < arrival (g p.1) a T i ∧ arrival (g p.1) a T i < hi p.1).card
  have hK (K : ℕ) : Measurable fun x => ((Finset.range K).filter
      fun i => lo x < arrival (g x) a T i ∧ arrival (g x) a T i < hi x).card := by
    simp only [Finset.card_filter]
    refine Finset.measurable_sum _ fun i _ => ?_
    have ha := (measurable_arrival a T i).comp hg
    exact Measurable.ite ((measurableSet_lt hlo ha).inter (measurableSet_lt ha hhi))
      measurable_const measurable_const
  have hH : Measurable H := measurable_from_prod_countable_left fun K => hK K
  have hk : Measurable fun x => (x, g x a T) :=
    measurable_id.prodMk ((measurable_count_at a T).comp hg)
  have he : (fun x => cnt (g x) a T (lo x) (hi x)) = H ∘ fun x => (x, g x a T) :=
    funext fun _ => rfl
  rw [he]
  exact hH.comp hk

lemma measurable_low {g : γ → Counts} {w : γ → Time} (hg : Measurable g) (hw : Measurable w)
    (f : ℕ → ℤ) (T : Time) (m j : ℕ) : Measurable fun x => low (g x) f T (w x) m j := by
  unfold low
  split_ifs
  · exact measurable_top hg hw f T (j+1)
  · exact measurable_const

lemma measurable_along {g h : γ → Counts} {w : γ → Time} (hg : Measurable g)
    (hh : Measurable h) (hw : Measurable w) (f : ℕ → ℤ) (T : Time) (m : ℕ) :
    Measurable fun x => along (g x) (h x) f T (w x) m :=
  Finset.measurable_sum _ fun j _ =>
    measurable_cnt hg (measurable_low hh hw f T m j) (measurable_top hh hw f T j) (f j) T

end Meas

end TetrominoDeposition.Ages.Noise

/-
Finite time grids. A cell ends at a strictly positive grid point and starts
at the preceding grid point, with zero adjoined as an implicit origin.
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section
noncomputable section

open scoped NNReal

namespace TetrominoDeposition.CountingPath

abbrev Grid := Finset ℝ≥0
abbrev Record := ℝ≥0 → ℕ

def cells (T : Grid) (s t : ℝ≥0) : Grid := T.filter fun u => s < u ∧ u ≤ t

@[simp] lemma mem_cells {T : Grid} {s t u : ℝ≥0} :
    u ∈ cells T s t ↔ u ∈ T ∧ s < u ∧ u ≤ t :=
  Finset.mem_filter

@[simp] lemma cells_self (T : Grid) (t : ℝ≥0) : cells T t t = ∅ := by
  ext u
  simp

def prev (T : Grid) (t : ℝ≥0) := (T.filter (· < t)).sup id

lemma prev_lt {t : ℝ≥0} (T : Grid) (ht : 0 < t) : prev T t < t :=
  (Finset.sup_lt_iff ht).mpr fun _ hu => (Finset.mem_filter.mp hu).2

lemma prev_ge {T : Grid} {s t : ℝ≥0} (hs : s ∈ T) (hst : s < t) : s ≤ prev T t :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hs, hst⟩)

lemma prev_mem (T : Grid) (t : ℝ≥0) : prev T t = 0 ∨ prev T t ∈ T := by
  unfold prev
  rcases (T.filter (· < t)).eq_empty_or_nonempty with h | h
  · left
    rw [h, Finset.sup_empty]
    rfl
  · right
    obtain ⟨u, hu, he⟩ := Finset.sup_mem_of_nonempty (f := id) h
    rw [← he]
    exact (Finset.mem_filter.mp hu).1

lemma cells_split {T : Grid} {s t : ℝ≥0} (hst : s ≤ t) :
    cells T 0 s ∪ cells T s t = cells T 0 t := by
  ext u
  simp only [Finset.mem_union, mem_cells]
  constructor
  · rintro (⟨hu, h, h'⟩ | ⟨hu, h, h'⟩)
    · exact ⟨hu, h, h'.trans hst⟩
    · exact ⟨hu, lt_of_le_of_lt bot_le h, h'⟩
  · rintro ⟨hu, h, h'⟩
    exact (le_or_gt u s).imp (fun l => ⟨hu, h, l⟩) (fun l => ⟨hu, l, h'⟩)

lemma cells_disjoint {T : Grid} {a b c d : ℝ≥0} (h : b ≤ c) :
    Disjoint (cells T a b) (cells T c d) := by
  refine Finset.disjoint_left.mpr fun _ hi hj => ?_
  exact (not_lt_of_ge ((mem_cells.mp hi).2.2.trans h)) (mem_cells.mp hj).2.1

lemma sum_split {M : Type*} [AddCommMonoid M] (T : Grid) (x : ℝ≥0 → M)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∑ i ∈ cells T 0 s, x i) + (∑ i ∈ cells T s t, x i) = ∑ i ∈ cells T 0 t, x i := by
  rw [← Finset.sum_union (cells_disjoint le_rfl), cells_split hst]

lemma cells_insert {T : Grid} {t : ℝ≥0} (ht : t ∈ T) (h : 0 < t) :
    cells T 0 t = insert t (cells T 0 (prev T t)) := by
  ext u
  simp only [mem_cells, Finset.mem_insert]
  constructor
  · rintro ⟨hu, h0, hut⟩
    exact hut.eq_or_lt.imp id fun l => ⟨hu, h0, prev_ge hu l⟩
  · rintro (rfl | ⟨hu, h0, hup⟩)
    · exact ⟨ht, h, le_rfl⟩
    · exact ⟨hu, h0, hup.trans (prev_lt T h).le⟩

/-- Summing adjacent increments reconstructs every specified endpoint. -/
lemma telescope {M : Type*} [AddCommMonoid M] (T : Grid) (F d : ℝ≥0 → M)
    (h0 : F 0 = 0) (hd : ∀ i ∈ T, 0 < i → F (prev T i) + d i = F i)
    (t : ℝ≥0) (ht : t = 0 ∨ t ∈ T) :
    ∑ i ∈ cells T 0 t, d i = F t := by
  rcases eq_or_ne t 0 with rfl | h
  · simp [h0]
  have pos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm h)
  have hm := ht.resolve_left h
  have hn : t ∉ cells T 0 (prev T t) :=
    fun he => (prev_lt T pos).not_ge (mem_cells.mp he).2.2
  rw [cells_insert hm pos, Finset.sum_insert hn, add_comm,
    telescope T F d h0 hd _ (prev_mem T t), hd t hm pos]
termination_by (cells T 0 t).card
decreasing_by
  rw [cells_insert hm pos, Finset.card_insert_of_notMem hn]
  exact Nat.lt_succ_self _

def rate (T : Grid) (i : ℝ≥0) := if i ∈ T then i - prev T i else 0

lemma length_sum (T : Grid) {t : ℝ≥0} (ht : t = 0 ∨ t ∈ T) :
    ∑ i ∈ cells T 0 t, rate T i = t := by
  refine telescope T id (rate T) rfl (fun i hi hp => ?_) t ht
  simp only [id, rate, ite_eq_left hi]
  exact add_tsub_cancel_of_le (prev_lt T hp).le

lemma interval_length (T : Grid) {s t : ℝ≥0} (hs : s = 0 ∨ s ∈ T)
    (ht : t ∈ T) (hst : s ≤ t) :
    ∑ i ∈ cells T s t, rate T i = t - s := by
  have h := sum_split T (rate T) hst
  rw [length_sum T hs, length_sum T (.inr ht)] at h
  conv_rhs => rw [← h, add_tsub_cancel_left]

def count (T : Grid) (x : Record) (t : ℝ≥0) := ∑ i ∈ cells T 0 t, x i

@[simp] lemma count_zero (T : Grid) (x : Record) : count T x 0 = 0 := by simp [count]

lemma count_mono (T : Grid) (x : Record) : Monotone (count T x) := by
  intro s t h
  unfold count
  rw [← sum_split T x h]
  exact Nat.le_add_right _ _

lemma count_sub (T : Grid) (x : Record) {s t : ℝ≥0} (h : s ≤ t) :
    count T x t - count T x s = ∑ i ∈ cells T s t, x i := by
  unfold count
  rw [← sum_split T x h, Nat.add_sub_cancel_left]

end TetrominoDeposition.CountingPath

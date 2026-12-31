/-
Le Chen. Cumulative mass up to a position and the associated quantile. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Flow
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

namespace Pack

variable {ι α β : Type} [Fintype ι] [LinearOrder α] [LinearOrder β]
  {m : ι → ℝ} {f : ι → α} {t u : ℝ} {x y : α}

def left (m : ι → ℝ) (f : ι → α) (x : α) : ℝ :=
  ∑ i, if f i < x then m i else 0

def right (m : ι → ℝ) (f : ι → α) (x : α) : ℝ :=
  ∑ i, if f i ≤ x then m i else 0

def Rank (m : ι → ℝ) (f : ι → α) (t : ℝ) (x : α) : Prop :=
  t ∈ Ioc (left m f x) (right m f x)

lemma right_eq (m : ι → ℝ) (f : ι → α) (x : α) :
    right m f x = left m f x + ∑ i, if f i = x then m i else 0 := by
  rw [right,left,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (f i) x with h|h|h
  · simp [h,h.le,h.ne]
  · simp [h]
  · simp [h.not_ge,h.ne',h.not_gt]

lemma rank_lt (hm : ∀ i, 0 ≤ m i) (hx : Rank m f t x) (hy : Rank m f u y)
    (hxy : x < y) : t < u := by
  refine hx.2.trans_lt ((Finset.sum_le_sum ?_).trans_lt hy.1)
  intro i _
  by_cases hi : f i ≤ x
  · simp [hi,hi.trans_lt hxy]
  · rw [ite_eq_right hi]
    split <;> simp [hm]

lemma Rank.unique (hm : ∀ i, 0 ≤ m i) (hx : Rank m f t x) (hy : Rank m f t y) : x = y :=
  le_antisymm (le_of_not_gt fun h => lt_irrefl t (rank_lt hm hy hx h))
    (le_of_not_gt fun h => lt_irrefl t (rank_lt hm hx hy h))

lemma Rank.space (hx : Rank m f t x) (hy : Rank m f u x)
    (hcap : (∑ i, if f i = x then m i else 0) ≤ 1) : u < t+1 := by
  have hu := hy.2
  rw [right_eq] at hu
  exact hu.trans_lt (add_lt_add_of_lt_of_le hx.1 hcap)

lemma Rank.push (hm : ∀ j, 0 ≤ m j) {i : ι} (hx : Rank m f t (f i))
    {g : ι → β} (hg : ∀ j k, f j ≤ f k → g j ≤ g k) : Rank m g t (g i) := by
  constructor
  · refine (Finset.sum_le_sum ?_).trans_lt hx.1
    intro j _
    by_cases h : g j < g i
    · have hh := lt_of_not_ge fun h' => h.not_ge (hg _ _ h')
      simp [h,show f j < f i from hh]
    · rw [ite_eq_right h]
      split <;> simp [hm]
  · refine hx.2.trans (Finset.sum_le_sum ?_)
    intro j _
    by_cases h : f j ≤ f i
    · simp [h,hg _ _ h]
    · rw [ite_eq_right h]
      split <;> simp [hm]

end Pack

end TetrominoDeposition.Shells.Interior

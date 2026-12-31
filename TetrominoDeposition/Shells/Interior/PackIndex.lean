/-
Le Chen. Every offset in the mass interval has an index. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.PackRank

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

namespace Pack

variable {ι α : Type} [Fintype ι] [LinearOrder α] {m : ι → ℝ} {t : ℝ}

lemma rank_exists (f : ι → α) (ht : t ∈ Ioc 0 (∑ i, m i)) :
    ∃ i, Rank m f t (f i) := by
  have hn : (Finset.univ : Finset ι).Nonempty := by
    by_contra hem
    have h := ht.1.trans_le ht.2
    rw [Finset.not_nonempty_iff_eq_empty.mp hem,Finset.sum_empty] at h
    exact lt_irrefl _ h
  let I := Finset.univ.filter fun i => t ≤ right m f (f i)
  have hI : I.Nonempty := by
    obtain ⟨i,hi,he⟩ := Finset.univ.exists_max_image f hn
    have h (j) : f j ≤ f i := he j (Finset.mem_univ j)
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,by simpa [right,h] using ht.2⟩⟩
  obtain ⟨i,hi,hmin⟩ := I.exists_min_image f hI
  refine ⟨i,?_,(Finset.mem_filter.mp hi).2⟩
  let J := Finset.univ.filter fun j => f j < f i
  by_cases hj : J.Nonempty
  · obtain ⟨j,hj,hmax⟩ := J.exists_max_image f hj
    have hlt := (Finset.mem_filter.mp hj).2
    have he (k) : f k < f i ↔ f k ≤ f j :=
      ⟨fun h => hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ k,h⟩),
        fun h => h.trans_lt hlt⟩
    have hl : left m f (f i) = right m f (f j) := by simp only [left,right,he]
    rw [hl]
    exact lt_of_not_ge fun h => hlt.not_ge
      (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩))
  · have hh (j) : ¬ f j < f i := fun h => hj
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩⟩
    simpa [left,hh] using ht.1

end Pack

end TetrominoDeposition.Shells.Interior

/-
Le Chen. Integer windows and the cost of variation on a slab. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Interfaces
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Speed.RaysCost

def window (w R : ℝ) : Finset ℤ := Finset.Icc ⌊w-R⌋ ⌈w+R⌉

lemma mem_window {w R : ℝ} {y : ℤ} (hy : |(y:ℝ) - w| ≤ R) :
    y ∈ window w R := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  refine Finset.mem_Icc.mpr ⟨(Int.cast_le (R := ℝ)).mp ?_, (Int.cast_le (R := ℝ)).mp ?_⟩
  · linarith only [hl, Int.floor_le (w-R)]
  · linarith only [hu, Int.le_ceil (w+R)]

lemma window_ne (w : ℝ) {R : ℝ} (hR : 1 ≤ R) : (window w R).Nonempty := by
  refine ⟨⌊w⌋, mem_window (abs_le.mpr ⟨?_,?_⟩)⟩
  · linarith only [hR, Int.lt_floor_add_one w]
  · linarith only [hR, Int.floor_le w]

lemma window_size (w : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    ((⌈w+R⌉ : ℤ) : ℝ) - ((⌊w-R⌋ : ℤ) : ℝ) ≤ (4:ℝ)*R := by
  linarith only [hR, Int.ceil_lt_add_one (w+R), Int.lt_floor_add_one (w-R)]

lemma chain (f : ℤ → ℝ) {a b y : ℤ} (hy : y ∈ Finset.Icc a b) :
    f y ≤ f a + ∑ j ∈ Finset.Ico a b, |f (j+1) - f j| := by
  have aux : ∀ i : ℤ, a ≤ i → f i ≤ f a + ∑ j ∈ Finset.Ico a i, |f (j+1) - f j| := by
    intro i hi
    induction i, hi using Int.leInduction with
    | base => simp
    | succ i hi ih =>
      have he : Finset.Ico a (i+1) = insert i (Finset.Ico a i) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [he, Finset.sum_insert (by simp)]
      linarith only [ih, le_abs_self (f (i+1) - f i)]
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hy
  refine (aux y ha).trans (add_le_add le_rfl ?_)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hb)
    fun _ _ _ => abs_nonneg _

end TetrominoDeposition.Speed.RaysCost

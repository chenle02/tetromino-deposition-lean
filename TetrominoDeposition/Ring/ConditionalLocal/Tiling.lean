/-
Le Chen. Concatenate returns between aligned cuts, charging at most two cells per level. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLocal.Line
public import TetrominoDeposition.Ring.DyadicBox.Tiling
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Returns

open Graphical Confined Box Lift

variable {n : Counts} {m : Cell.Bits} {s a t : Time} {x : ℤ} {J : Set ℤ}
  {v A B : ℝ}

lemma home.raise (h : home n m x J v s t A) (hab : A ≤ B) :
    home n m x J v s t B := by
  intro y hy z hz
  obtain ⟨q,V,hV,hq,hr⟩ := h y hy z hz
  exact ⟨q,V,hV,(sub_le_sub_left hab _).trans hq,hr⟩

lemma home.empty (n : Counts) (m : Cell.Bits) (hx : x ∈ J) (v : ℝ) (a : Time) :
    home n m x J v a a 0 := by
  intro y hy z hz
  rw [mem_singleton_iff] at hy hz
  subst y z
  have no : ∀ u ∈ Ioc a a, ¬ring n x u := fun _ hz => (hz.1.not_ge hz.2).elim
  exact ⟨0,{x},singleton_subset_iff.mpr hx,by simp,(route_empty no).mpr ⟨rfl,rfl,rfl⟩⟩

lemma home.merge (hs : s ≤ a) (ht : a ≤ t)
    (h : home n m x J v s a A) (g : home n m x J v a t B) :
    home n m x J v s t (A+B) := by
  intro y hy z hz
  rw [mem_singleton_iff] at hy hz
  subst y z
  obtain ⟨q,V,hV,hq,hr⟩ := h x rfl x rfl
  obtain ⟨p,U,hU,hp,hl⟩ := g x rfl x rfl
  have path := trace_join hs (show Ioc a t ⊆ Ioi a from fun _ hu => hu.1) hl hr
  rw [Ioc_union_Ioc_eq_Ioc hs ht] at path
  exact ⟨q+p,U ∪ V,union_subset hU hV,by rw [Int.cast_add];linarith only [hq,hp],path⟩

lemma line_raise (h : line s t x J v A n m) (hab : A ≤ B) :
    line s t x J v B n m := by
  intro a b hs ha ht w hi ho hw y hy z hz
  obtain ⟨q,V,hV,hq,hr⟩ := h _ _ hs ha ht _ hi ho hw _ hy _ hz
  exact ⟨q,V,hV,(sub_le_sub_left hab _).trans hq,hr⟩

/-- A level before the first test can be covered by its two children. -/
def cells (n : Counts) (m : Cell.Bits) (s t : Time) (x : ℤ) (J : Set ℤ) (v : ℝ)
    (j : ℕ) (A : ℝ) : Prop :=
  ∀ i < 2^j, home n m x J v (grid s t j i) (grid s t j (i+1)) A

lemma cells.up {j : ℕ} (h : cells n m s t x J v (j+1) A) (hab : A + A ≤ B) :
    cells n m s t x J v j B := by
  intro i hi
  have hlt := Nat.mul_le_mul_right 2 (Nat.succ_le_of_lt hi)
  rw [← pow_succ] at hlt
  have hg (l : ℕ) : grid s t (j+1) (l*2) = grid s t j l := by
    simpa using grid_refine s t (Nat.le_succ j) l
  rw [← hg i,← hg (i+1),show (i+1)*2 = i*2+1+1 by omega]
  exact (home.merge (grid_mono s t _ (Nat.le_succ _)) (grid_mono s t _ (Nat.le_succ _))
    (h (i*2) (by omega)) (h (i*2+1) (by omega))).raise hab

lemma line_tile (hn : regular n) (hst : s ≤ t) (hx : x ∈ J) (hv : 0 ≤ v)
    (k : ℕ) (E : ℕ → ℝ) (he : ∀ j ≤ k, 0 ≤ E j)
    (hc : ∀ j ≤ k, cells n m s t x J v j (E j)) :
    line s t x J v (2 * (∑ j ∈ Finset.range (k+1), E j) +
      2 * v * (((t:ℝ)-s)/2^k)) n m := by
  refine line_of_aligned hn m hst hx hv (mul_nonneg zero_le_two
    (Finset.sum_nonneg fun j hj => he j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))) k ?_
  intro p q hp hq
  refine tile (fun i j => home n m x J v (grid s t k i) (grid s t k j)) k E he
    (fun _ _ => home.empty n m hx v _) (fun _ _ _ _ h g => g.raise h) ?_ ?_ p q hp hq
  · intro i j l _ _ hij hjl _
    exact home.merge (grid_mono s t k hij) (grid_mono s t k hjl)
  · intro j hj i hi
    rw [grid_refine s t hj,grid_refine s t hj]
    exact hc j hj i hi

end TetrominoDeposition.Ring.Returns

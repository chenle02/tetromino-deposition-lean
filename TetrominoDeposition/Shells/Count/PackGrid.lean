/-
Le Chen. Packing a bounded rectangle by the original test cells. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ)

/-- A common packing bound, counting indices even at repeated centres. -/
def packCount (C : ℝ) (D : ℕ) : ℕ := 7 * (⌈2 * (C+4)⌉₊ + 1) * D

private lemma pack_cell {x a d w : ℝ} {n : ℕ} (hw : 0 < w) (hn : 2*d ≤ n)
    (hx : |x-a| ≤ d*w) :
    ∃ i ∈ Finset.range (n+1), x ∈ Icc (a-d*w+i*w) (a-d*w+i*w+w) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  let c := (x-(a-d*w))/w
  have h₀ : 0 ≤ c := div_nonneg (by linarith) hw.le
  have hc : c ≤ n := by
    apply (div_le_iff₀ hw).mpr
    linarith only [hu,mul_le_mul_of_nonneg_right hn hw.le]
  refine ⟨⌊c⌋₊,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le hc)),?_,?_⟩
  · linarith only [(le_div_iff₀ hw).mp (Nat.floor_le h₀)]
  · linarith only [(div_lt_iff₀ hw).mp (Nat.lt_floor_add_one c)]

variable {I : Type} [Fintype I] {N r W C : ℝ} {D : ℕ} {z : I → Centre}

lemma pack_rectangle (hr : 0 < r) (hW : 2 ≤ W) (hp : Packed N r W D z)
    (J : Finset I) (a : Centre)
    (hs : ∀ i ∈ J, |(z i).1-a.1| ≤ 3*r ∧ |(z i).2-a.2| ≤ (C+4)*W) :
    J.card ≤ packCount C D := by
  classical
  let grid := Finset.range 7 ×ˢ Finset.range (⌈2*(C+4)⌉₊ + 1)
  let l (n : ℕ) := a.1-3*r+n*r
  let u (n : ℕ) := a.2-(C+4)*W+n*W
  let cell (q : ℕ × ℕ) := Finset.univ.filter fun i =>
    (z i).1 ∈ Icc (l q.1) (l q.1+r) ∧ (z i).2 ∈ Icc (u q.2) (u q.2+W)
  have hsub : J ⊆ grid.biUnion cell := by
    intro i hi
    obtain ⟨hx,hy⟩ := hs i hi
    obtain ⟨j,hj,hx'⟩ := pack_cell (n := 6) hr (by norm_num) hx
    obtain ⟨k,hk,hy'⟩ := pack_cell (show 0 < W by linarith) (Nat.le_ceil _) hy
    exact Finset.mem_biUnion.mpr ⟨(j,k),Finset.mem_product.mpr ⟨hj,hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx',hy'⟩⟩
  refine (Finset.card_le_card hsub).trans
    ((Finset.card_biUnion_le_card_mul grid cell D (fun q _ => hp.2 (l q.1) (u q.2))).trans_eq ?_)
  simp [grid,packCount]

end TetrominoDeposition.Shells.Count

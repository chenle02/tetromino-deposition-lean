/-
Le Chen. Exact and quantitative inward rounding of line returns. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLocal.Inward
public import TetrominoDeposition.Ring.ConditionalLocal.LineExtend
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Returns

open Graphical Confined Box

variable {n : Counts} {s t : Time} {x : ℤ} {J : Set ℤ} {v E : ℝ}

/-- Testing ordinary windows on all the grids also covers both endpoint faces. -/
lemma line_iff (hn : regular n) (m : Cell.Bits) (hst : s ≤ t) (hx : x ∈ J)
    (hv : 0 ≤ v) (he : 0 ≤ E) :
    line s t x J v E n m ↔ tests s t (fun a b => home n m x J v a b E) := by
  constructor
  · intro h k i j hij hj
    have hs : s ≤ grid s t k i := le_self_add
    have ht := grid_end hst hj
    have ok := h _ _ hs (grid_mono s t k hij) ht _ Ioo_subset_Ioc_self Ioc_subset_Icc_self
      (fun _ hz => ⟨hs.trans_lt hz.1,hz.2.trans ht⟩)
    intro y hy z hz
    obtain ⟨q,V,hV,hq,path⟩ := ok y hy z hz
    exact ⟨q,V,hV,hq,(segment_ordinary _ _ _ _ _ _ _ _).mp path⟩
  · intro h a b hs hab ht w hi ho _
    rcases hab.eq_or_lt with hab|hab
    · subst b
      apply line_stay hn m hx ho
      rw [sub_self,mul_zero,zero_sub]
      exact neg_nonpos.mpr he
    obtain ⟨k,i,j,hij,hj,hai,hjb,keep⟩ := inside hs hab ht hv E
    exact line_fill hn hai (grid_mono s t k hij) hjb hi ho keep (h k i j hij hj)

/-- At one fixed mesh the total extra centring is at most two mesh lengths
times the velocity, including the case of an interval with no interior cell. -/
lemma line_of_aligned (hn : regular n) (m : Cell.Bits) (hst : s ≤ t) (hx : x ∈ J)
    (hv : 0 ≤ v) (he : 0 ≤ E) (k : ℕ)
    (ha : ∀ i j : ℕ, i ≤ j → j ≤ 2^k → home n m x J v (grid s t k i) (grid s t k j) E) :
    line s t x J v (E + 2 * v * (((t:ℝ)-s)/2^k)) n m := by
  intro a b hs hab ht w hi ho _
  rcases hab.eq_or_lt with hab|hab
  · subst b
    apply line_stay hn m hx ho
    rw [sub_self,mul_zero,zero_sub]
    have hp := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
    exact neg_nonpos.mpr (add_nonneg he (mul_nonneg
      (mul_nonneg (by norm_num) hv) (div_nonneg hp (by positivity))))
  by_cases hl : 2 * (((t:ℝ)-s)/2^k) < (b:ℝ)-a
  · obtain ⟨i,j,hij,hj,hai,hjb,hlen⟩ := inward hs hab.le ht k hl
    refine line_fill hn hai (grid_mono s t k hij) hjb hi ho ?_ (ha i j hij hj)
    intro q hq
    linarith only [hq,mul_le_mul_of_nonneg_left hlen hv]
  apply line_stay hn m hx ho
  linarith only [he,mul_le_mul_of_nonneg_left (not_lt.mp hl) hv]

end TetrominoDeposition.Ring.Returns

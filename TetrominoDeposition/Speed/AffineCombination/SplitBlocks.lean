/-
Le Chen. Unit A3 AffineCombination: splitting one route on consecutive
time windows into block routes with exact list and weight totals, using
`blkList` and `blkWts` of `RouteJoin`.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.RouteJoin
public import TetrominoDeposition.Cell.CutRoute

@[expose] public section
noncomputable section

open MeasureTheory Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

lemma blkList_congr {lists lists' : ℕ → List ℤ} {k : ℕ}
    (h : ∀ j, j < k → lists j = lists' j) :
    blkList lists k = blkList lists' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [blkList]
    rw [h k (by omega), ih (fun j hj => h j (by omega))]

lemma blkWts_congr {wts wts' : ℕ → ℤ} {k : ℕ}
    (h : ∀ j, j < k → wts j = wts' j) :
    blkWts wts k = blkWts wts' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [blkWts]
    rw [h k (by omega), ih (fun j hj => h j (by omega))]

lemma split_blocks_exact {n : Counts} {b : Marks} {cuts : ℕ → Time}
    (hcuts : Monotone cuts) (k : ℕ) {cs : List ℤ} {y x q : ℤ}
    (hr : Route n b (cuts 0) y (Ioc (cuts 0) (cuts k)) cs x q) :
    ∃ (pos wts : ℕ → ℤ) (lists : ℕ → List ℤ),
      pos 0 = x ∧ pos k = y ∧ blkWts wts k = q ∧ blkList lists k = cs ∧
      (∀ j, j < k → Route n b (cuts j) (pos (j + 1))
        (Ioc (cuts j) (cuts (j + 1))) (lists j) (pos j) (wts j)) := by
  induction k generalizing y cs q with
  | zero =>
    cases hr with
    | stop no =>
      refine ⟨fun _ => x, fun _ => 0, fun _ => [], rfl, rfl, rfl, rfl, ?_⟩
      intro j hj
      omega
    | @step _ _ u _ _ _ _ _ _ hu _ _ _ _ _ =>
      simp at hu
  | succ k ih =>
    have h0k : cuts 0 ≤ cuts k := hcuts (Nat.zero_le k)
    have hkk1 : cuts k ≤ cuts (k + 1) := hcuts (by omega)
    obtain ⟨z, l_suf, e_pre, a_pre, d_suf, hl, he, hcat, hq⟩ :=
      cut_route h0k hkk1 hr
    obtain ⟨pos, wts, lists, hp0, hpk, hwk, hlk, hblk⟩ := ih he
    let pos' : ℕ → ℤ := fun i => if i < k + 1 then pos i else y
    let wts' : ℕ → ℤ := fun i => if i < k then wts i else d_suf
    let lists' : ℕ → List ℤ := fun i => if i < k then lists i else l_suf
    have hpos_lt (i : ℕ) (hi : i < k + 1) : pos' i = pos i := by
      simp only [pos', ite_eq_left hi]
    have hwts_lt (i : ℕ) (hi : i < k) : wts' i = wts i := by
      simp only [wts', ite_eq_left hi]
    have hlst_lt (i : ℕ) (hi : i < k) : lists' i = lists i := by
      simp only [lists', ite_eq_left hi]
    have hpos_k1 : pos' (k + 1) = y := by simp [pos']
    have hwts_k : wts' k = d_suf := by simp [wts']
    have hlst_k : lists' k = l_suf := by simp [lists']
    refine ⟨pos', wts', lists', ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpos_lt 0 (by omega)]
      exact hp0
    · exact hpos_k1
    · have hwsum : blkWts wts' k = blkWts wts k :=
        blkWts_congr (fun j hj => hwts_lt j hj)
      have hbw : blkWts wts' (k + 1) = blkWts wts' k + wts' k := rfl
      rw [hbw, hwsum, hwk, hwts_k]
      exact hq.symm
    · have hlsum : blkList lists' k = blkList lists k :=
        blkList_congr (fun j hj => hlst_lt j hj)
      have hbl : blkList lists' (k + 1) = lists' k ++ blkList lists' k := rfl
      rw [hbl, hlst_k, hlsum, hlk]
      exact hcat.symm
    · intro j hj
      by_cases hjk : j < k
      · rw [hpos_lt j (by omega), hpos_lt (j + 1) (by omega),
          hwts_lt j hjk, hlst_lt j hjk]
        exact hblk j hjk
      · have hjeq : j = k := by omega
        subst j
        have hposk' : pos' k = pos k := hpos_lt k (by omega)
        simpa only [hpos_k1, hposk', hpk, hwts_k, hlst_k] using hl

end A3
end Rays
end TetrominoDeposition.Speed

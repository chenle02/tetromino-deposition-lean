/-
Le Chen. Single launches on the arcs as a fixed schedule. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SplitRest.Target
public import TetrominoDeposition.Ring.ExteriorModel.Words

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.SplitRest

open Graphical Confined Lift Crossing Exterior TwoChances ExteriorModel
open scoped Classical

variable {L : ℕ} [NeZero L] {n : Counts}

def single (L : ℕ) [NeZero L] (n : Counts) (k : Cell.Bits) (j : ℕ) : Background (2*L) :=
  (jump (2*L) n j, letter (2*L) n k j, false)

/-- Record each arc launch once, in chronological order, with its own mark. -/
def singles (L : ℕ) [NeZero L] (n : Counts) (k : Cell.Bits) (r : Time) :=
  ((List.range (total (sites (2*L) n) r)).filter fun j =>
    decide ((letter (2*L) n k j).1 ∈ arcs L)).map (single L n k)

lemma standing (hn : regular n) (k : Cell.Bits) (r : Time) :
    fixedOutside (arcs L)ᶜ r (singles L n k r) := by
  refine ⟨fun i => not_congr (arcs_twin i), ?_, ?_⟩
  · rw [singles, List.pairwise_map]
    refine (List.pairwise_lt_range.filter _).imp_of_mem ?_
    intro a b _ hb hab
    exact jump_lt hn hab (List.mem_range.mp (List.mem_filter.mp hb).1)
  · intro d hd
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
    obtain ⟨hr, ha⟩ := List.mem_filter.mp hj
    exact ⟨(jump_spec hn (List.mem_range.mp hr)).choose_spec.2.2,
      fun h => h (of_decide_eq_true ha)⟩

lemma cut_singles {T u s : Time} (h : Cut (2*L) n T u s) (hn : regular n)
    {i : ZMod (2*L)} (hi : ring n i.val u) (k : Cell.Bits) :
    singles L n k T = singles L n k s ++
      (if i ∈ arcs L then
        [(u, (i, Cell.cell (k (i.val, Function.leftLim (n i.val) u))), false)] else []) := by
  have hj : jump (2*L) n (total (sites (2*L) n) s) = u := by
    rw [← h.prior_eq hn]; exact jump_eq hn hi
  rw [singles, singles, h.total_eq hn hi, List.range_succ, List.filter_append, List.map_append]
  congr 1
  rw [List.filter_singleton, h.letter_eq hn hi k]
  by_cases ha : i ∈ arcs L <;> simp [ha, single, h.letter_eq hn hi k, hj]

/-- Silencing the exterior does not change the arc schedule, including its
actual jump times. Ranks of those same launches can change. -/
lemma singles_rst (hn : regular n) (k : Cell.Bits) (T : Time) :
    singles L n k T = singles L (rst (exterior L)ᶜ n) (rstB (exterior L)ᶜ k) T := by
  have hr := rst_regular (exterior L)ᶜ hn
  induction hk : total (sites (2*L) n) T using Nat.strong_induction_on generalizing T with
  | _ m ih =>
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · have h0 : total (sites (2*L) (rst (exterior L)ᶜ n)) T = 0 :=
      Nat.eq_zero_of_le_zero ((total_rst_le _ n T).trans hk.le)
    simp [singles, hk, h0]
  · obtain ⟨u, s, h, i, hi⟩ := last_cut hn (hk ▸ hpos)
    have h' := cut_rst h (exterior L)ᶜ
    have hlt : total (sites (2*L) n) s < m := by rw [← hk, h.total_eq hn hi]; omega
    rw [cut_singles h hn hi, ih _ hlt s rfl]
    by_cases ha : i ∈ arcs L
    · have hA : ((i.val : ℕ) : ℤ) ∈ (exterior L)ᶜ := ha
      have hi' : ring (rst (exterior L)ᶜ n) i.val u := by unfold ring; rw [rst_in hA]; exact hi
      rw [cut_singles h' hr hi']
      simp only [rstB, ite_eq_left hA, rst_in hA]
    · rw [ite_eq_right ha, List.append_nil]
      have hs : total (sites (2*L) (rst (exterior L)ᶜ n)) s =
          total (sites (2*L) (rst (exterior L)ᶜ n)) T := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [sites]
        rw [← h'.after j, h'.before j]
        by_cases hj : ((j.val : ℕ) : ℤ) ∈ (exterior L)ᶜ
        · rw [rst_in hj]
          have hne : ((j.val : ℕ) : ℤ) ≠ ((i.val : ℕ) : ℤ) := fun he => ha (show (i.val : ℤ) ∈ (exterior L)ᶜ from he ▸ hj)
          exact ((hn _).2.2.2.2 u hi |>.2 _ hne).symm
        · rw [rst_out hj, leftLim_zero]
      rw [singles, singles, hs]

lemma singles_merge {n₁ n₂ : Counts} {k₁ k₂ : Cell.Bits}
    (hm : regular (mergeCounts L n₁ n₂)) (h₂ : regular n₂) (r : Time) :
    singles L (mergeCounts L n₁ n₂) (mergeBits L k₁ k₂) r = singles L n₂ k₂ r := by
  rw [singles_rst hm, singles_rst h₂, rst_merge_int, rstB_merge_int]

end TetrominoDeposition.Ring.SplitRest

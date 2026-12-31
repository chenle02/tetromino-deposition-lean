/-
Le Chen. Round inwards on the unit grid translated with the slab. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerConnectionWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.PowerConnection

open Graphical SpatialTest

variable {α : unitInterval} {S : Scale α}
  {s₀ s t : Time} {i x y : ℤ}

/-- The time index runs only up to the length of this slab, even if it
starts very late. -/
def times (L : Time) := Finset.range (⌈(L : ℝ)⌉₊ + 1)

def atIndex (s₀ : Time) (m : ℕ) : Time := s₀ + m

lemma index_mem {u L : Time} (h : u ≤ s₀ + L) : ⌈(u : ℝ) - s₀⌉₊ ∈ times L := by
  have le : (u : ℝ) ≤ (s₀ : ℝ) + L := by exact_mod_cast h
  apply Finset.mem_range.mpr
  exact Nat.lt_succ_of_le (Nat.ceil_le.mpr ((show (u : ℝ) - s₀ ≤ L by linarith).trans
    (Nat.le_ceil _)))

lemma left_index {L : Time} (hs : s₀ ≤ s) (hu : s ≤ s₀ + L) :
    ∃ m ∈ times L, s ≤ atIndex s₀ m ∧ (atIndex s₀ m : ℝ) ≤ (s : ℝ) + 1 := by
  refine ⟨_, index_mem hu, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, atIndex, NNReal.coe_add, NNReal.coe_natCast]
    linarith [Nat.le_ceil ((s : ℝ) - s₀)]
  · rw [atIndex, NNReal.coe_add, NNReal.coe_natCast]
    linarith [Nat.ceil_lt_add_one (sub_nonneg.mpr (show (s₀ : ℝ) ≤ s by exact_mod_cast hs))]

/-- If t is exactly on the grid, go back a full unit, so that the
inner interval ending at its last launch lies strictly below t. -/
lemma right_index {L : Time} (hs : s₀ < t) (hu : t ≤ s₀ + L) :
    ∃ m ∈ times L, atIndex s₀ m < t ∧ (t : ℝ) ≤ (atIndex s₀ m : ℝ) + 1 := by
  let n := ⌈(t : ℝ) - s₀⌉₊
  have h : (s₀ : ℝ) < t := by exact_mod_cast hs
  have hn : (t : ℝ) - s₀ ≤ n := Nat.le_ceil _
  have hp : 0 < n := by exact_mod_cast (sub_pos.mpr h).trans_le hn
  have eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hp, Nat.cast_one]
  refine ⟨n - 1, Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le n 1)
    (Finset.mem_range.mp (index_mem hu))), ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, atIndex, NNReal.coe_add, NNReal.coe_natCast, eq]
    have hn' : (n : ℝ) < (t : ℝ) - s₀ + 1 := Nat.ceil_lt_add_one (sub_pos.mpr h).le
    linarith
  · rw [atIndex, NNReal.coe_add, NNReal.coe_natCast, eq]
    linarith

lemma rounding (hs : s₀ ≤ s) (ht : t ≤ s₀ + S.L)
    (hd : S.ε * S.L ≤ (t : ℝ) - s) :
    ∃ m ∈ times S.L, ∃ n ∈ times S.L,
      s ≤ atIndex s₀ m ∧ atIndex s₀ n < t ∧
      (t : ℝ) - s ≤ (atIndex s₀ n : ℝ) - atIndex s₀ m + 2 ∧
      Span S (atIndex s₀ m) (atIndex s₀ n) := by
  have hst : s < t := by
    exact_mod_cast sub_pos.mp ((mul_pos S.he S.positive).trans_le hd)
  obtain ⟨m, hm, ha, ham⟩ := left_index hs (hst.le.trans ht)
  obtain ⟨n, hn, hb, hbn⟩ := right_index (hs.trans_lt hst) ht
  have e : (s₀ : ℝ) ≤ atIndex s₀ m := by exact_mod_cast hs.trans ha
  have f : (atIndex s₀ n : ℝ) ≤ (s₀ : ℝ) + S.L := by exact_mod_cast hb.le.trans ht
  exact ⟨m, hm, n, hn, ha, hb, by linarith, ⟨by linarith [S.room], by linarith⟩⟩

end TetrominoDeposition.Cell.PowerConnection

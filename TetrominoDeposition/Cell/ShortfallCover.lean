/-
Le Chen. An integer cover whose size is independent of the age. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.ShortfallInterval

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Shortfall

variable {d b D : ℝ} {i : ℤ} {n : ℕ}

def indices (d D : ℝ) := Finset.Icc (-⌈2*D/d⌉) ⌈2*D/d⌉

lemma size (hd : 0 < d) (hb : 1 ≤ b) (hb' : 2/d ≤ b) :
    1 ≤ ⌊d*b^2⌋₊ ∧ (⌊d*b^2⌋₊:ℝ) ≤ d*b^2 ∧ d*b^2 ≤ 2*(⌊d*b^2⌋₊:ℝ) := by
  have h : 2 ≤ d*b^2 := by
    rw [mul_comm,← div_le_iff₀ hd]
    exact hb'.trans (by nlinarith)
  have hh := Nat.lt_floor_add_one (d*b^2)
  exact ⟨Nat.le_floor (by norm_num; linarith),Nat.floor_le (by linarith),by linarith⟩

lemma cover_index (hd : 0 < d) (hD : 1 ≤ D) (hn : 1 ≤ n)
    (h : d*b^2 ≤ 2*(n:ℝ)) (hi : i ∈ Ring.exitStarts 0 (D*b^2)) :
    ∃ j : ↥(indices d D), near n (j.val * n) i := by
  have hD' := zero_lt_one.trans_le hD
  have hj := Int.le_ceil (2*D/d)
  have hj' : 0 ≤ (⌈2*D/d⌉:ℝ) := le_trans (by positivity) hj
  have ht : D*b^2 ≤ (⌈2*D/d⌉:ℝ) * n := by
    have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hj) (sq_nonneg b)
    have h₂ := mul_le_mul_of_nonneg_left h hj'
    linarith
  rw [Ring.exitStarts,Finset.mem_toList,Finset.mem_Icc,Int.ceil_le,Int.le_floor] at hi
  have hx : -⌈2*D/d⌉ * (n:ℤ) ≤ i ∧ i ≤ ⌈2*D/d⌉ * (n:ℤ) := by
    constructor <;> apply (Int.cast_le (R := ℝ)).mp <;> push_cast <;> linarith [hi.1,hi.2]
  have hp : 0 < (n:ℤ) := by omega
  refine ⟨⟨i/n,Finset.mem_Icc.mpr
    ⟨(Int.le_ediv_iff_mul_le hp).mpr hx.1,Int.ediv_le_of_le_mul hp hx.2⟩⟩,?_⟩
  change -(n:ℤ) ≤ i-i/n*n ∧ i-i/n*n ≤ n
  rw [mul_comm (i/(n:ℤ)),←Int.emod_def]
  exact ⟨(by omega : -(n:ℤ) ≤ 0).trans (Int.emod_nonneg _ hp.ne'),
    (Int.emod_lt_of_pos _ hp).le⟩

end Shortfall

end TetrominoDeposition.Cell

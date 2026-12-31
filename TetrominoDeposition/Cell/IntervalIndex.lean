/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.WeightedBlock

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

def column (b : ℕ) (i : ℤ) (k : ℕ) := (k : ℤ)+i*b

lemma column_exists {b : ℕ} (hb : 0 < b) (x : ℤ) :
    ∃ (i : ℤ) (k : Fin b), x = column b i k := by
  have hp : (0:ℤ) < b := by positivity
  have h := Int.emod_nonneg x hp.ne'
  have hl := Int.emod_lt_of_pos x hp
  refine ⟨x / b,⟨(x % b).toNat,by omega⟩,?_⟩
  simp only [column,Int.toNat_of_nonneg h,mul_comm (x/(b:ℤ))]
  exact (Int.emod_add_mul_ediv x b).symm

lemma column_radius {b D : ℕ} (i : ℤ) (j k : Fin b)
    (h : |(j:ℤ)-column b i k| ≤ 4*(D:ℤ)) :
    |i| ≤ ((1 + 4*D/b : ℕ) : ℤ) := by
  have hj : (j : ℤ) < b := by exact_mod_cast j.isLt
  have hk : (k : ℤ) < b := by exact_mod_cast k.isLt
  have hd : (4:ℤ)*D < ((4*D/b:ℕ) + 1 : ℤ)*b := by
    have hb : 0 < b := j.pos
    rw [mul_comm _ (b : ℤ)]
    exact_mod_cast Nat.lt_mul_div_succ (4*D) hb
  have he := abs_le.mp h
  unfold column at he
  push_cast
  have hp : (0:ℤ) < b := by omega
  have q (a : ℤ) (ha : a*b < (↑(4*D/b:ℕ) + 2 : ℤ)*b) :
      a ≤ 1 + (↑(4*D/b:ℕ) : ℤ) := by
    have := lt_of_mul_lt_mul_right ha hp.le
    omega
  exact abs_le.mpr ⟨neg_le.mp (q (-i) (by linarith)), q i (by linarith)⟩

end TetrominoDeposition.Cell

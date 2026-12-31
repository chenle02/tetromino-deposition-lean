/-
Le Chen. Pair the lower tail with the next block of equal length. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.MedianCDF
public import TetrominoDeposition.Ring.ComparisonTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

lemma poissonTerm_positive {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < poissonTerm k n := by
  unfold poissonTerm
  positivity

lemma poissonTerm_step (k : ℕ) (x : ℝ) :
    ((k:ℝ)+1) * poissonTerm (k+1) x = x * poissonTerm k x := by
  unfold poissonTerm
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  have h : (k:ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma mirror_mass (n j : ℕ) (hj : j < n) :
    poissonTerm (n-1-j) n ≤ poissonTerm (n+j) n := by
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  induction j with
  | zero =>
    have he := poissonTerm_step (n-1) n
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hn] at he
    simp only [Nat.sub_zero,Nat.add_zero]
    exact (mul_left_cancel₀ hn'.ne' he).symm.le
  | succ j ih =>
    let u := n-1-(j+1)
    have hu : u+1 = n-1-j := by dsimp [u]; omega
    have hl := poissonTerm_step u n
    have hr := poissonTerm_step (n+j) n
    rw [hu] at hl
    have hc : ((u:ℝ)+1) + ((↑(n+j):ℝ)+1) = 2*n := by
      rw [← Nat.cast_succ,← Nat.cast_succ,← Nat.cast_add]
      exact_mod_cast (show u+1+(n+j+1) = 2*n by dsimp [u]; omega)
    have hb : ((u:ℝ)+1) * ((↑(n+j):ℝ)+1) ≤ (n:ℝ)*n := by
      nlinarith [sq_nonneg (((u:ℝ)+1) - (n:ℝ))]
    rw [← Nat.add_assoc]
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)*((↑(n+j):ℝ)+1) by positivity)
    calc
      _ = (((u:ℝ)+1) * ((↑(n+j):ℝ)+1)) * poissonTerm (n-1-j) n := by
        rw [mul_right_comm,mul_right_comm ((u:ℝ)+1),hl]
      _ ≤ (n:ℝ)*n * poissonTerm (n+j) n :=
        mul_le_mul hb (ih (by omega)) (poissonTerm_positive hn _).le (by positivity)
      _ = _ := by rw [mul_assoc,mul_assoc,hr]

end TetrominoDeposition.Ring

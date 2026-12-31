/-
Le Chen. Compare the two caps with the selected level. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripChoicesGrid
public import TetrominoDeposition.Cell.MedianRampsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripChoices

lemma factor {H : ℕ} (hH : 2040000 ≤ (H:ℝ)) :
    20 * (base H)^4 * momentOrder H < (base H)^100 := by
  let A := base H
  have h : 20 < A := by have hx : 40000000 ≤ A := (base_multiple hH).2.1; linarith
  have hA : 1 ≤ A := by linarith
  have hh : (H:ℝ) < A := by
    rw [show A = (2:ℝ)^H from Real.rpow_natCast _ _]
    exact_mod_cast (Nat.lt_two_pow_self (n:=H))
  have hq : momentOrder H ≤ A^10 := pow_le_pow_left₀ (Nat.cast_nonneg _) hh.le _
  calc
    _ ≤ 20*A^4*A^10 := mul_le_mul_of_nonneg_left hq (by change 0 ≤ 20*A^4; positivity)
    _ < A*A^4*A^10 := by gcongr
    _ = A^15 := by ring
    _ ≤ _ := pow_le_pow_right₀ hA (by decide)

lemma ratios {H d : ℕ} {T : Time} {R : ℝ} {S : Time → ℝ}
    (hs : RampScales T R S) (hd : d ≤ 100*H)
    (hr : (T:ℝ)/R ≤ (length H T d:ℝ)) :
    let Y := S (length H T d)
    0 < Y ∧ (count H d:ℝ)*Y^2 ≤ 4*(S T)^2 ∧ (base H)^100*Y ≤ 2*S T := by
  intro Y
  obtain ⟨hy,_,hy'⟩ := hs.piece _ hr (length_range hd T).2
  have ht : 0 < T := by exact_mod_cast hs.time
  have h : (count H d:ℝ)*Y^2 ≤ 4*(S T)^2 := by
    simpa only [mul_one,one_pow,one_mul] using
      calibrated_price ht (horizon H d T) zero_le_one zero_le_one hy.le hy' 1
  refine ⟨hy,h,le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) hs.main.le)⟩
  rw [mul_pow,← pow_mul,mul_pow,show (2:ℝ)^2 = 4 by norm_num]
  exact (mul_le_mul_of_nonneg_right (grid_bounds hd).1 (sq_nonneg _)).trans h

lemma compare {A q S Y z : ℝ} (ha : 1 ≤ A) (hq : 0 < q) (hy : 0 < Y)
    (hz : S/(10*A^2) ≤ z) (hf : 20*A^4*q < A^100) (hm : A^100*Y ≤ 2*S) :
    A^2*Y ≤ 2*S ∧ A^2*Y < z/q := by
  refine ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by decide : 2 ≤ 100))
    hy.le).trans hm,(lt_div_iff₀ hq).mpr (lt_of_lt_of_le ?_ hz)⟩
  apply (lt_div_iff₀ (by positivity : 0 < 10*A^2)).mpr
  have h := (mul_lt_mul_of_pos_right hf hy).trans_le hm
  linarith only [h]

end StripChoices

end TetrominoDeposition.Cell

/-
Le Chen. Taylor bound with a common positive exponential majorant. Book, Chapter 16
(E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.Interface

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical

variable {θ K H Y : ℝ}

private lemma pos_square (hy : 0 ≤ Y) : Y^2 ≤ 2 * Real.exp Y := by
  have h := Real.pow_div_factorial_le_exp Y hy 2
  norm_num [Nat.factorial] at h
  linarith only [h]

lemma exp_small (hθ : 0 < θ) (hθ' : θ ≤ 1) (H : ℝ) :
    Real.exp (θ*H) ≤ 1 + Real.exp (2*H) := by
  rcases le_total H 0 with hn|hp
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ.le hn)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (show θ ≤ 2 by linarith) hp)).trans (le_add_of_nonneg_left zero_le_one)

lemma strip_taylor (hθ : 0 < θ) (hθ' : θ ≤ 1) (hk : θ*K ≤ 1)
    (hK : 0 < K) (hl : -K ≤ Y) (hu : Y ≤ max (-K) H) :
    Real.exp (θ*Y) ≤ 1 + θ*Y + θ^2*(K^2 + 2*Real.exp (2*H)) := by
  have he := Real.exp_pos (2*H)
  have hpos (hy : 0 ≤ Y) : Y ≤ H := (le_max_iff.mp hu).resolve_left (by linarith)
  by_cases h : |θ*Y| ≤ 1
  · have hs : Y^2 ≤ K^2 + 2*Real.exp (2*H) := by
      rcases le_total Y 0 with hn|hp
      · apply le_add_of_le_of_nonneg _ (by positivity)
        exact sq_le_sq.mpr (by rwa [abs_of_nonpos hn,abs_of_pos hK,neg_le])
      · exact le_add_of_nonneg_of_le (sq_nonneg _) ((pos_square hp).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (show Y ≤ 2*H by linarith only [hp,hpos hp])) (by norm_num)))
    have hr := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h)
    rw [mul_pow] at hr
    linarith only [hr,mul_le_mul_of_nonneg_left hs (sq_nonneg θ)]
  have hbig : 1 < θ*Y := by
    have hn := mul_le_mul_of_nonneg_left hl hθ.le
    exact (lt_abs.mp (lt_of_not_ge h)).resolve_right (by linarith only [hn,hk])
  have hy : 0 < Y := pos_of_mul_pos_right (zero_lt_one.trans hbig) hθ.le
  have hs : Real.exp (θ*Y) ≤ (θ*Y)^2 * Real.exp (θ*Y) :=
    le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith)
  have hx : Real.exp Y * Real.exp (θ*Y) ≤ Real.exp (2*H) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hθ' hy.le,hpos hy.le]
  refine hs.trans (le_add_of_nonneg_of_le (by linarith only [hbig]) ?_)
  rw [mul_pow,mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (sq_nonneg _) ?_) (sq_nonneg _)
  linarith only [hx,mul_le_mul_of_nonneg_right (pos_square hy.le) (Real.exp_pos (θ*Y)).le]

end TetrominoDeposition.Cell.PhysicalConfinement

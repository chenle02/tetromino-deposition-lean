/-
Le Chen. The grid cardinality estimate in the form used for concentration. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Diameter.PowerGeometry
public import TetrominoDeposition.Shells.Diameter.PowerNoise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

open Variables (Scales)

lemma power_count {M m R W c : ℝ} (hM : 1 ≤ M) (hm : 1 ≤ m) (hm' : m ≤ M)
    (hR : 0 < R) (hW : 0 < W) (hc : 0 < c) (hr : 8*M^(3*c)*R ≤ m*W) :
    R ≤ m*W ∧ 8*m*R/W ≤ M^2 ∧ M^c*(8*m*R/W) ≤ (m*M^(-c))^2 := by
  have hp := Real.one_le_rpow hM (by positivity : 0 ≤ 3*c)
  have hn := zero_le_one.trans hm
  have hu : M^(3*c)*(8*m*R/W) ≤ m^2 := by
    rw [← mul_div_assoc,div_le_iff₀ hW]
    linarith only [mul_le_mul_of_nonneg_left hr hn]
  refine ⟨(le_mul_of_one_le_left hR.le (by linarith only [hp])).trans hr,?_,?_⟩
  · exact (le_mul_of_one_le_left (by positivity) hp).trans
      (hu.trans (pow_le_pow_left₀ hn hm' 2))
  have hM₀ := zero_lt_one.trans_le hM
  have hid : (M^(-c))^2*M^(3*c) = M^c := by
    rw [← Real.rpow_two,← Real.rpow_mul hM₀.le,← Real.rpow_add hM₀]
    congr 1
    ring
  rw [mul_pow,← hid,mul_assoc,mul_comm (m^2)]
  exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)

variable {S : Scales} {v : ℝ → ℝ}

lemma power_cost {t m η M : ℝ} (h : S.Physical v) (ht : 0 < t)
    (hm : 1 ≤ m) (hM : 1 ≤ M) (hu : M^η*S.W (m*t) ≤ m*S.W t) :
    M^η*S.B (m*t) ≤ m*S.B t := by
  have hmt := le_mul_of_one_le_left ht.le hm
  have hh := h.mono ht (ht.trans_le hmt) hmt
  have hp := (h.pos t ht).trans_le hh
  have hM₀ := zero_le_one.trans hM
  apply le_of_mul_le_mul_right _ (h.pos t ht)
  change M^η*(S.B (m*t))^2 ≤ m*(S.B t)^2 at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hh (mul_nonneg (Real.rpow_nonneg hM₀ η) hp.le)]

end TetrominoDeposition.Shells.Diameter

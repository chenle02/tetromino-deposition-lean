/-
Le Chen. Absorb the exceptional terms in the desired one-cut probability. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

/-- A single exception allowance pays for the products of the two
grid counts and the cost of dropping the good event. -/
lemma tally_rate {b i j m q x p δ ε : ℝ}
    (hb : 0 ≤ b) (hi : 0 ≤ i) (hj : 0 ≤ j) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hx : 0 < x) (hx' : x ≤ 1) (hp : 0 < p) (hε : 0 ≤ ε)
    (hI : i ≤ q) (hJ : j ≤ q) (hδ : δ ≤ ε) (hB : b ≤ ε+j*ε)
    (h : 2*q^2*ε ≤ x) :
    b + (m*x*(10 + j*b) + j*i*δ) / (p*m/2) ≤ (1+24/p)*x := by
  have hq' := zero_le_one.trans hq
  have hjb : q*b ≤ x := by
    refine le_trans (mul_le_mul_of_nonneg_left hB hq') (le_trans ?_ h)
    have he : ε+j*ε ≤ 2*q*ε := by
      rw [two_mul,add_mul]
      exact add_le_add (le_mul_of_one_le_left hε hq) (mul_le_mul_of_nonneg_right hJ hε)
    exact (mul_le_mul_of_nonneg_left he hq').trans_eq (by ring)
  have hbx : b ≤ x := (le_mul_of_one_le_left hb hq).trans hjb
  have hbj := ((mul_le_mul_of_nonneg_right hJ hb).trans hjb).trans hx'
  have hjd : j*i*δ ≤ m*x := by
    refine le_trans (mul_le_mul_of_nonneg_left hδ (mul_nonneg hj hi)) ?_
    refine le_trans ?_ (h.trans (le_mul_of_one_le_left hx.le hm))
    refine mul_le_mul_of_nonneg_right ?_ hε
    exact (mul_le_mul hJ hI hi hq').trans
      ((sq q).symm.le.trans (le_mul_of_one_le_left (sq_nonneg _) one_le_two))
  rw [add_mul,one_mul]
  refine add_le_add hbx ?_
  have hm' := zero_lt_one.trans_le hm
  apply (div_le_iff₀ (half_pos (mul_pos hp hm'))).mpr
  have he : 24/p*x*(p*m/2) = m*x*11 + m*x := by
    field_simp
    ring
  rw [he]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hbj]) (mul_pos hm' hx).le) hjd

end TetrominoDeposition.Shells.Diameter

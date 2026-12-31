/-
Le Chen. Comparison with the radius used for observation. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Motion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

/-- A common allowance for the two different physical units. -/
def account (D : Setup) (A : ℝ) := A^(D.k+2)

/-- The large duration T for the estimates can exceed the radius r.
R bounds both their ratio and the reserve A. -/
structure Measuring (D : Setup) (j : ℕ) (X : AxisZ) (T A R : ℝ) : Prop
    extends Frame D j X T A where
  large : D.L ≤ radius j
  lo : radius j ≤ T
  hi : T ≤ R*radius j
  cap : A ≤ R

namespace Measuring
variable (f : Measuring D j X T A R)
include f

lemma R1 : 1 ≤ R := f.hA1.trans f.cap
lemma R0 : 0 < R := f.hA0.trans_le f.cap
lemma r0 : 0 < radius j := zero_lt_one.trans_le (D.unit.trans f.large)
lemma br : 0 < D.S.B (radius j) := D.phys.pos _ f.r0
lemma W : 0 < D.S.W (radius j) := D.phys.W_pos f.r0

lemma W_le : D.S.W T ≤ R * D.S.W (radius j) :=
  (D.phys.upperWidth (D.threshold.trans f.large) f.lo).trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ f.r0).mpr f.hi) f.W.le)

lemma B_le : D.S.B T ≤ R * D.S.B (radius j) := by
  have h := (D.phys.ratios _ _ (D.threshold.trans f.large) f.lo).2.2
  have hs : Real.sqrt (T/radius j) ≤ R := Real.sqrt_le_iff.mpr
    ⟨f.R0.le,((div_le_iff₀ f.r0).mpr f.hi).trans (by nlinarith [f.R1])⟩
  exact (div_le_iff₀ f.br).mp (h.trans hs)

lemma translate {x y : ℝ} (hy : 0 < y) (hx : x ≤ R*y) :
    A^(D.k+1)*x ≤ account D R*y := by
  refine (mul_le_mul_of_nonneg_left hx (pow_nonneg f.hA0.le _)).trans ?_
  rw [account,pow_succ R (D.k+1),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ f.hA0.le f.cap _) f.R0.le) hy.le

lemma size : A^(D.k+1)*D.S.W T ≤ account D R * D.S.W (radius j) :=
  f.translate f.W f.W_le

lemma price : A^(D.k+1)*D.S.B T ≤ account D R * D.S.B (radius j) :=
  f.translate f.br f.B_le

lemma cost : 3*A^D.k*D.S.B T ≤ account D R * D.S.B (radius j) := by
  refine (mul_le_mul_of_nonneg_right ?_ f.hB.le).trans f.price
  rw [pow_succ, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [f.hA8]) (pow_nonneg f.hA0.le _)

lemma err : A^3*D.S.B T ≤ account D R * D.S.B (radius j) :=
  (mul_le_mul_of_nonneg_right (f.A_power (by have := D.k_large; omega : 3 ≤ D.k+1)) f.hB.le).trans
    f.price

end Measuring

end TetrominoDeposition.Shells.Variables

/-
Le Chen. Close both alternatives of the contraction in normalized displacement. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Variables.FastPrice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

lemma Setup.adjacent (D : Setup) (hu : D.L ≤ u) (h : D.J*u = T) :
    u ≤ T ∧ D.S.B T ≤ D.J * D.S.B u ∧ D.S.W T ≤ D.J * D.S.W u ∧
      D.B₀*D.S.W T ≤ D.J/4 * D.S.W u := by
  have ht := D.threshold.trans hu
  have h0 := zero_lt_one.trans_le (D.unit.trans hu)
  have hj : 1 ≤ D.J := by linarith [D.shrink]
  have hul := (le_mul_of_one_le_left h0.le hj).trans_eq h
  have hr : T/u = D.J := by rw [← h,mul_div_cancel_right₀ _ h0.ne']
  have hb := (D.phys.ratios u T ht hul).2.2
  have hw := D.phys.upperWidth ht hul
  have hw' := D.phys.smallWidth ht hul
  rw [hr] at hb hw hw'
  refine ⟨hul,(div_le_iff₀ (D.phys.pos _ h0)).mp (hb.trans
    (Real.sqrt_le_iff.mpr ⟨D.J_pos.le,by nlinarith⟩)),hw,?_⟩
  refine (mul_le_mul_of_nonneg_left hw' (zero_le_one.trans D.big.le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right D.ratio (D.phys.W_pos h0).le

lemma slow_case (D : Setup) (hu : D.L ≤ u) (h : D.J*u = T)
    {x y : ℝ} (hx : |x| ≤ A^4*D.S.W T) (hw : |y/u| ≤ D.B₀*|x/T|) :
    |y| ≤ A^4/2*D.S.W u := by
  have hu' := zero_lt_one.trans_le (D.unit.trans hu)
  have ht := (mul_pos D.J_pos hu').trans_eq h
  rw [abs_div,abs_div,abs_of_pos hu',abs_of_pos ht,← mul_div_assoc,div_le_div_iff₀ hu' ht] at hw
  rw [← h,mul_left_comm] at hw
  have hw1 : D.J * |y| ≤ D.B₀*|x| :=
    le_of_mul_le_mul_right (by linarith only [hw]) hu'
  have h1 := mul_le_mul_of_nonneg_left hx (zero_le_one.trans D.big.le)
  have h2 := mul_le_mul_of_nonneg_left (D.adjacent hu h).2.2.2 (show 0 ≤ A^4 by positivity)
  apply le_of_mul_le_mul_left _ D.J_pos
  linarith only [hw1,h1,h2,mul_nonneg (show 0 ≤ A^4 by positivity)
    (mul_nonneg D.J_pos.le (D.phys.W_pos hu').le)]

lemma fast_case (D : Setup) (hu : D.L ≤ u) (h : D.J*u = T)
    (hA : 1 ≤ A) (ha : 2+40*D.F.C*D.J ≤ A)
    {y : ℝ} (hp : D.F.Φ u y ≤ 20*(A^3*D.S.B T)) :
    |y| ≤ A^4/2*D.S.W u := by
  have hu' := zero_lt_one.trans_le (D.unit.trans hu)
  have h3 := one_le_pow₀ (n:=3) hA
  have h1 : D.F.Φ u y ≤ 20*A^3*D.J*D.S.B u := by
    linarith only [hp,mul_le_mul_of_nonneg_left (D.adjacent hu h).2.1 (zero_le_one.trans h3)]
  refine ((D.linear u hu).disp D.phys D.shape hu' hu'.le le_rfl h1).trans
    (mul_le_mul_of_nonneg_right ?_ (D.phys.W_pos hu').le)
  linarith only [h3,mul_le_mul_of_nonneg_right ha (zero_le_one.trans h3)]

end TetrominoDeposition.Shells.Variables

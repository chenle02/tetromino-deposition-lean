/-
Le Chen. Fitting the connection cost into the polynomial allowance. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Contract

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

namespace Frame
variable (f : Frame D j X T A)
include f

lemma rate_pow {l : ℕ} (hl : l ≤ D.k) :
    A^l * D.S.B T ≤ A^D.k * D.S.B T :=
  mul_le_mul_of_nonneg_right (f.A_ex hl) f.hB.le

lemma small_error (sm : SlowEnough D T A) : 2*(A^3 * D.S.B T) ≤ D.q*T := by
  have hb : D.S.B T ≤ D.S.W T := by
    change D.S.B T ≤ D.S.B T ^ 2
    nlinarith [f.hB1]
  have h23 : 2*A^3 ≤ A^6 := by
    have ht : 2*A^3 ≤ A^4 := by
      rw [pow_succ A 3,mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [f.hA8]) (pow_nonneg f.hA0.le _)
    exact ht.trans (f.A_power (by decide))
  rw [← mul_assoc]
  exact (mul_le_mul h23 hb f.hB.le (pow_nonneg f.hA0.le 6)).trans
    (le_trans sm (mul_le_mul_of_nonneg_right (min_le_left _ _) f.ht0.le))

lemma cheap_power :
    2*D.F.C*(A^6)^D.F.m + 2*A^3 ≤ A^D.k := by
  have h1 : 2*D.F.C+2 ≤ A := by linarith [f.margin,D.C_pos]
  have h2 : A^3 ≤ A^(6*D.F.m) :=
    f.A_power (by have := D.shape.m_ge; omega)
  rw [← pow_mul]
  have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg f.hA0.le (6*D.F.m))
  have h4 := f.A_power (show 6*D.F.m + 1 ≤ D.k by unfold Setup.k expense; omega)
  rw [pow_succ A (6*D.F.m)] at h4
  linarith only [h2,h3,h4]

lemma cone_poly (sm : SlowEnough D T A) {z : ℝ} (hz : |z| ≤ A^5*D.S.W T) :
    |z| ≤ D.q*T ∧
    (1+D.ε)*D.F.Φ T z + 2*(A^3*D.S.B T) ≤ A^D.k*D.S.B T := by
  have hq := (f.slow_speed sm (hz.trans (mul_le_mul_of_nonneg_right
    (f.A_power (by decide : 5 ≤ 6)) f.hW.le))).1
  refine ⟨hq,?_⟩
  have hq' : D.q ≤ D.F.q := by linarith [cap_small D.shape,D.q_pos]
  have hc := D.poly T f.ht z (hq.trans (mul_le_mul_of_nonneg_right hq' f.ht0.le))
  have h1 : 1 + |z| / D.S.W T ≤ A^6 := by
    have h2 := mul_le_mul_of_nonneg_right f.hA8 (pow_nonneg f.hA0.le 5)
    rw [pow_succ A 5]
    linarith [f.A_one 5,(div_le_iff₀ f.hW).mpr hz]
  have h4 := D.shape.nonneg _ z f.ht0.le
  have h3 := pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (abs_nonneg z) f.hW.le))
    h1 D.F.m
  linarith only [hc,h4,mul_le_mul_of_nonneg_left h3 (mul_nonneg D.C_pos.le f.hB.le),
    mul_le_mul_of_nonneg_right f.cheap_power f.hB.le,mul_le_mul_of_nonneg_right D.half h4]

lemma limited (sm : SlowEnough D T A) (pace : Paced D T A p)
    (len : p.duration = T) (he : Efficient D T A p) : Limited D T A p := by
  unfold Efficient PriceAt at he
  rw [len] at he
  exact he.trans (f.cone_poly sm (le_trans pace (mul_le_mul_of_nonneg_right
    (f.A_power (by decide : 4 ≤ 5)) f.hW.le))).2

end Frame

end TetrominoDeposition.Shells.Variables

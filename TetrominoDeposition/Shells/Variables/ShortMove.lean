/-
Le Chen. Comparing the two widths when an endpoint moves. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.ShortBill

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}
variable {C gap : ℝ}

lemma width_ratio (D : Setup) (ht : D.L ≤ t) (hu : D.L ≤ T)
    (h : T ≤ 2*t) : D.S.W T ≤ 2*D.S.W t := by
  have h0 := zero_lt_one.trans_le (D.unit.trans ht)
  rcases le_total t T with he|he
  · exact (D.phys.upperWidth (D.threshold.trans ht) he).trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ h0).mpr h) (D.phys.W_pos h0).le)
  · exact (D.phys.W_mono (zero_lt_one.trans_le (D.unit.trans hu)) he).trans
      (le_mul_of_one_le_left (D.phys.W_pos h0).le (by norm_num))

lemma Regime.small_displacement (g : Regime D j X σ M U (δ*radius j)) (ht : δ*radius j ≤ t)
    (hδ : δ ≤ 1) : δ*D.S.W (radius j) ≤ D.S.W t := by
  have h0 := g.pos
  have hs := D.phys.upperWidth (D.threshold.trans g.floor)
    (mul_le_of_le_one_left (radius_pos j).le hδ)
  rw [div_mul_eq_div_div_swap,div_self (radius_pos _).ne',one_div] at hs
  have hd : 0 < δ := pos_of_mul_pos_left h0 (radius_pos _).le
  exact ((le_inv_mul_iff₀ hd).mp hs).trans (D.phys.W_mono h0 ht)

lemma Regime.changed (g : Regime D j X σ M U (δ*radius j)) (hδ : δ ≤ 1)
    (ht : δ*radius j ≤ t) (hT : δ*radius j ≤ T)
    (h₁ : T ≤ 2*t) (h₂ : t ≤ 2*T) :
    reserve σ M j T^4*D.S.W T + δ*D.S.W (radius j) ≤ reserve σ M j t^5*D.S.W t := by
  have f := g.ready ht
  have f' := g.ready hT
  have ha := (reserve_change j g.tune.pos g.margin.pos.le f'.ht0 f.ht0
    (by norm_num : (0:ℝ) ≤ 2) h₁ h₂).trans (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) g.tune.one).trans
      (Real.rpow_one _).le) f.hA0.le)
  have h₃ := mul_le_mul (pow_le_pow_left₀ f'.hA0.le ha 4)
    (width_ratio D f.ht f'.ht h₁) f'.hW.le (by have := f.hA0; positivity)
  refine (add_le_add h₃ (g.small_displacement ht hδ)).trans ?_
  rw [pow_succ _ 4]
  have hx := mul_le_mul_of_nonneg_right (g.margin.big.trans (g.above ht))
    (pow_nonneg f.hA0.le 4)
  linarith only [mul_le_mul_of_nonneg_right hx f.hW.le,
    mul_le_mul_of_nonneg_right (f.A_one 4) f.hW.le,f.hW]

lemma Frame.other_site (f : Frame D j X t A) {x y : ℤ}
    (h : nearSite (A^(D.N-2)*D.S.W t) x)
    (h' : |(y:ℝ)-x| ≤ A^5*D.S.W t) : nearSite (A^D.N*D.S.W t) y := by
  apply from_anchor h h'
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ f.hW.le
  have hg : D.k+2 ≤ D.N := D.gap
  have hk := D.k_large
  have hs := f.A_power (by omega : 5 ≤ D.N-2)
  have he := f.A_power (by omega : D.N-2+1 ≤ D.N)
  rw [pow_succ] at he
  linarith only [he,hs,mul_le_mul_of_nonneg_right f.hA8 (pow_nonneg f.hA0.le (D.N-2)),
    f.A_one (D.N-2)]

end TetrominoDeposition.Shells.Variables

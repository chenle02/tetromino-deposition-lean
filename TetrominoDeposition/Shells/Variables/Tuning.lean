/-
Le Chen. The change of reserve and the space needed on both sides of the radius. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Variables.Reserve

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

structure Tuning (D : Setup) (σ : ℝ) : Prop where
  pos : 0 < σ
  one : σ ≤ 1
  pay : σ*(D.k:ℝ) < D.S.a
  room : 1 ≤ σ*((D.N-3:ℕ):ℝ)
  ratio : (D.J^σ)^4 ≤ 2

structure Margin (D : Setup) (M : ℝ) : Prop where
  head : minimumSize D ≤ M
  far : 2+40*D.F.C*D.J ≤ M
  jump : 2^(D.N-1)*D.J ≤ M
  big : 64 ≤ M

lemma Margin.one (h : Margin D M) : 1 ≤ M := by linarith [h.big]
lemma Margin.pos (h : Margin D M) : 0 < M := zero_lt_one.trans_le h.one

namespace Tuning
variable (z : Tuning D σ)
include z

lemma change (j : ℕ) (hM : 0 ≤ M) (ht : 0 < t) :
    reserve σ M j (D.J*t) ≤ 2*reserve σ M j t ∧
      reserve σ M j (D.J*t)^4 ≤ 2*reserve σ M j t^4 := by
  have hj : 1 ≤ D.J := by linarith [D.shrink]
  have he := le_mul_of_one_le_left ht.le hj
  have h := reserve_change j z.pos hM (mul_pos D.J_pos ht) ht D.J_pos.le le_rfl
    (he.trans (le_mul_of_one_le_left (ht.le.trans he) hj))
  have hh := hM.trans (reserve_lo j z.pos hM ht)
  refine ⟨h.trans (mul_le_mul_of_nonneg_right ?_ hh),?_⟩
  · exact le_trans ((pow_one (D.J^σ)).symm.le.trans
      (pow_le_pow_right₀ (Real.one_le_rpow hj z.pos.le) (by decide : 1 ≤ 4))) z.ratio
  · refine (pow_le_pow_left₀ (hM.trans (reserve_lo _ z.pos hM (mul_pos D.J_pos ht))) h 4).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right z.ratio (pow_nonneg hh _)

lemma reach (j : ℕ) (hM : 1 ≤ M) (ht : 0 < t) :
    M * stretch j t ≤ reserve σ M j t^(D.N-2) := by
  have hm := stretch_lo j ht
  have hn := D.gap
  have hk := D.k_large
  change D.k+2 ≤ D.N at hn
  have h1 : stretch j t ≤ (stretch j t ^ σ)^(D.N-3) := by
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hm)]
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hm z.room)
  have h2 := reserve_lo j z.pos (zero_le_one.trans hM) ht
  rw [show D.N-2=D.N-3+1 by omega,pow_succ']
  exact mul_le_mul h2 (h1.trans (pow_le_pow_left₀
    (Real.rpow_nonneg (zero_le_one.trans hm) σ)
    (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hm) _) hM) _))
    (zero_le_one.trans hm) (zero_le_one.trans (hM.trans h2))

lemma scope (j : ℕ) (hM : 1 ≤ M) (ht : D.L ≤ t) :
    Scope D.S j D.N t (reserve σ M j t) := by
  have ht0 := zero_lt_one.trans_le (D.unit.trans ht)
  have ha := hM.trans (reserve_lo j z.pos (zero_le_one.trans hM) ht0)
  have h := (le_mul_of_one_le_left (zero_le_one.trans (stretch_lo j ht0)) hM).trans
    ((z.reach j hM ht0).trans (pow_le_pow_right₀ ha (Nat.sub_le _ _)))
  exact ⟨D.threshold.trans ht,ha,(div_le_iff₀ (radius_pos _)).mp ((le_max_left _ _).trans h),
    (div_le_iff₀ ht0).mp ((le_max_right _ _).trans h)⟩

end Tuning

end TetrominoDeposition.Shells.Variables

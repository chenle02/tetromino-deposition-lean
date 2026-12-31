/-
Le Chen. Paying for the time gap and the endpoints. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Block

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}
variable {C gap : ℝ}

structure Bounds (D : Setup) (H K gap M C : ℝ) : Prop where
  h1 : 1 ≤ H
  k1 : 1 ≤ K
  gap_pos : 0 < gap
  span_hi : D.J*(2*H) ≤ C
  sep : 1 ≤ C*gap
  sites : 2*K*C ≤ M

namespace Bounds
variable (h : Bounds D H K gap M C)
include h

lemma two : 2*H ≤ C :=
  (le_mul_of_one_le_left (by linarith [h.h1]) (by linarith [D.shrink] : 1 ≤ D.J)).trans h.span_hi
lemma c_one : 1 ≤ C := by linarith [h.h1,h.two]
lemma cp : 0 < C := zero_lt_one.trans_le h.c_one
lemma kc : K*C ≤ M :=
  by linarith [h.sites,mul_nonneg (zero_le_one.trans h.k1) h.cp.le]
lemma km : K ≤ M := (le_mul_of_one_le_right (zero_le_one.trans h.k1) h.c_one).trans h.kc
lemma cm : C ≤ M := (le_mul_of_one_le_left h.cp.le h.k1).trans h.kc
lemma hm : H ≤ M := by linarith [h.h1,h.two,h.cm]

lemma ratio (hT : gap*radius j ≤ T) : radius j ≤ C*T :=
  calc radius j
      ≤ C*gap*radius j := le_mul_of_one_le_left (radius_pos _).le h.sep
    _ ≤ C*T := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hT h.cp.le

lemma ceiling (ha : nearTime (H*radius j) a) (hb : nearTime (H*radius j) b) :
    elapsed a b ≤ C*radius j := by
  apply le_trans _ (mul_le_mul_of_nonneg_right h.two (radius_pos j).le)
  rw [mul_assoc]
  unfold elapsed
  linarith only [(abs_le.mp ha).1,(abs_le.mp hb).2]

lemma width (g : Regime D j X σ M U u) (ht : u ≤ t) (hg : gap*radius j ≤ t) :
    D.S.W (radius j) ≤ C*D.S.W t := by
  have f := g.ready ht
  rcases le_total (radius j) t with e|e
  · exact (D.phys.W_mono (radius_pos _) e).trans (le_mul_of_one_le_left f.hW.le h.c_one)
  · exact (D.phys.upperWidth f.c.ht e).trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ f.ht0).mpr (h.ratio hg)) f.hW.le)

lemma width_bounds (g : Regime D j X σ M U u) (ht : u ≤ t) (hg : gap*radius j ≤ t) :
    K*D.S.W (radius j) ≤ reserve σ M j t^D.k*D.S.W t ∧
    2*(K*D.S.W (radius j)) ≤ reserve σ M j t^4*D.S.W t := by
  have f := g.ready ht
  have h₁ := mul_le_mul_of_nonneg_left (h.width g ht hg) (zero_le_one.trans h.k1)
  rw [← mul_assoc] at h₁
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right
    (h.kc.trans ((g.above ht).trans (D.caps f.ha).1)) f.hW.le),?_⟩
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)
  rw [← mul_assoc 2 (K*C),← mul_assoc 2 K C] at h₂
  have h₃ := (pow_one _).symm.le.trans (f.A_power (by decide : 1 ≤ 4))
  exact h₂.trans (mul_le_mul_of_nonneg_right
    (h.sites.trans ((g.above ht).trans h₃)) f.hW.le)

end Bounds

end TetrominoDeposition.Shells.Variables

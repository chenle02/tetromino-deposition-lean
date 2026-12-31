/-
Le Chen. The order of the two continuity tolerances and the fixed return time. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Variables.Return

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

structure Accuracy (D : Setup) (σ M C gap δ η : ℝ) : Prop where
  res : Resolution D (M*C) δ η
  back : Resolution D M (2*δ) η
  bill : ShortBill D σ M δ (min η 1)
  gap_lt : 2*(D.J*(2*δ)) < gap
  positive : 0 < η

lemma accuracy (z : Tuning D σ) (hm : Margin D M)
    (w : Bounds D H K gap M C) (hη : 0 < η) :
    ∃ δ, Accuracy D σ M C gap δ η := by
  have hmc := mul_pos hm.pos w.cp
  obtain ⟨u,hu⟩ := exists_resolution D hmc hη
  obtain ⟨t,ht⟩ := exists_resolution D hm.pos hη
  obtain ⟨θ,hθ,bill⟩ := z.bill hm.pos.le (lt_min hη zero_lt_one)
  let c := gap/(8*D.J)
  have hj : 0 < 8*D.J := mul_pos (by norm_num) D.J_pos
  have hc : 0 < c := div_pos w.gap_pos hj
  let δ := min (min u (t/2)) (min θ c)
  have hl : 0 < δ := lt_min (lt_min hu.pos (half_pos ht.pos)) (lt_min hθ hc)
  have h₁ := (min_le_left _ _ : δ ≤ min u (t/2))
  have h₂ := (min_le_right _ _ : δ ≤ min θ c)
  have h₃ := (le_div_iff₀' hj).mp (h₂.trans (min_le_right _ _))
  exact ⟨δ,hu.reduce hmc hl (h₁.trans (min_le_left _ _)),
    ht.reduce hm.pos (by positivity) (by linarith only [h₁.trans (min_le_right _ _)]),
    bill δ (h₂.trans (min_le_left _ _)),by linarith only [h₃,w.gap_pos],hη⟩

lemma Accuracy.at_ends (h : Accuracy D σ M C gap δ η) : ShortBill D σ M δ η := by
  intro j t ht hu
  have hp := D.phys.pos _ (radius_pos j)
  exact (h.bill j t ht hu).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 4)) hp.le)

lemma Margin.weaken (m : Margin D M) (h : M ≤ R) : Margin D R :=
  ⟨m.head.trans h,m.far.trans h,m.jump.trans h,m.big.trans h⟩

theorem Bounds.all_paths (w : Bounds D H K gap M C)
    (g : Regime D j X σ M U (δ*radius j))
    (tol : Accuracy D σ M C gap δ η) (ha : A ≤ M) (o : ZeroOption) :
    BoundedPaths X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j))
      H K A (account D (M*C)) δ η ∧
    Connections X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j))
      H K gap (account D (M*C)) δ η ∧
    LongPaths X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j))
      H K (account D (M*C)) δ η U := by
  have hM := le_mul_of_one_le_right g.margin.pos.le w.c_one
  have hh := le_mul_of_one_le_left w.cp.le g.margin.one
  have ht := mul_le_of_le_one_left (radius_pos j).le tol.res.one
  exact ⟨bounded_at g.act g.large tol.res g.floor (g.margin.head.trans hM) w.h1
      (w.two.trans hh) (w.km.trans hM) (ha.trans hM) o,
    w.connections g tol.gap_lt tol.res.one tol.at_ends o,
    g.long ht tol.res g.floor w.h1 w.km
      (mul_le_mul_of_nonneg_left w.span_hi g.margin.pos.le) o⟩

end TetrominoDeposition.Shells.Variables

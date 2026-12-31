/-
Le Chen. Conclusion 2, including both endpoint perturbations. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.TwoEnds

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

lemma enough_gap (D : Setup) (j : ℕ) (h : 2*(D.J*(2*δ)) < gap) :
    2*(D.J*(2*(δ*radius j))) < gap*radius j := by
  simpa only [mul_assoc] using mul_lt_mul_of_pos_right h (radius_pos j)

theorem Bounds.connections (w : Bounds D H K gap M C)
    (g : Regime D j X σ M U (δ*radius j))
    (hg : 2*(D.J*(2*δ)) < gap) (hδ : δ ≤ 1) (bill : ShortBill D σ M δ η)
    (o : ZeroOption) :
    Connections X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j))
      H K gap (account D (M*C)) δ η := by
  have hlo := enough_gap D j hg
  have hm : δ*radius j ≤ gap*radius j := by
    linarith only [hlo,g.pos,mul_le_mul_of_nonneg_right D.shrink g.pos.le]
  intro a b x y pair
  refine ⟨w.least g hm pair,?_⟩
  intro _ a' b' x' y' pair' _ h₁ h₂ h₃ h₄ m m' h h'
  have hl := w.compare g hlo hδ bill pair pair' h₁ h₂ h₃ h₄ h h'
  rw [abs_sub_comm] at h₁ h₂ h₃ h₄
  have hr := w.compare g hlo hδ bill pair' pair h₁ h₂ h₃ h₄ h' h
  rw [abs_le]
  constructor <;> linarith only [hl,hr]

end TetrominoDeposition.Shells.Variables

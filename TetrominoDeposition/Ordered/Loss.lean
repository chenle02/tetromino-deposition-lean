module

public import TetrominoDeposition.Ordered.PairWeights
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {O X F A : Type*} [MeasurableSpace O] [MeasurableSpace X]
  [MeasurableSpace F] [MeasurableSpace A] {τ : Measure O} {Q : Measure X}
  {ν : Measure F} {ρ : Measure A} {m b : ℕ} {ε η M q C θ c S D R : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l r : Experiment Ω}

/-- Moving both rows of the determinant from bulk to full values.
Each row has total value ≤ S and total loss ≤ R. -/
lemma determinant_loss (hl : l.Bounds P c M S D R) (hr : r.Bounds P c M S D R)
    (hc : 0 ≤ c) (hS : 0 ≤ S) {B : ℝ}
    (hb : |l.bulkX P c * r.bulkY P c - l.bulkY P c * r.bulkX P c| ≤ B) :
    |l.fullX * r.fullY - l.fullY * r.fullX| ≤ B + 2*R*S := by
  obtain ⟨lx, ly, lf, lg, _⟩ := hl.sum_bounds hc
  obtain ⟨rx, ry, rf, rg, _⟩ := hr.sum_bounds hc
  have h1 := mul_le_mul_of_nonneg_left (show r.fullY ≤ S by linarith [hr.total])
    (sub_nonneg.mpr hl.x_loss)
  have h2 := mul_le_mul_of_nonneg_left (show r.fullX ≤ S by linarith [hr.total])
    (sub_nonneg.mpr hl.y_loss)
  have h3 := mul_le_mul_of_nonneg_left (show l.bulkY P c ≤ S by linarith [hl.total, hl.y_loss])
    (sub_nonneg.mpr hr.x_loss)
  have h4 := mul_le_mul_of_nonneg_left (show l.bulkX P c ≤ S by linarith [hl.total, hl.x_loss])
    (sub_nonneg.mpr hr.y_loss)
  have hs := mul_le_mul_of_nonneg_right hl.loss hS
  have ht := mul_le_mul_of_nonneg_right hr.loss hS
  have hu := mul_nonneg (sub_nonneg.mpr hl.x_loss) rg
  have hv := mul_nonneg (sub_nonneg.mpr hl.y_loss) rf
  have hw := mul_nonneg (sub_nonneg.mpr hr.x_loss) ly
  have hz := mul_nonneg (sub_nonneg.mpr hr.y_loss) lx
  rw [abs_le] at hb ⊢
  constructor <;> linarith

lemma scale_bulk {a u v Z : ℝ} {J : ℕ} (ht : 1 < θ)
    (h : |a| ≤ u + Real.exp (-((1-θ⁻¹)/4) * J) * (2*v + θ^J*u))
    (hu : c^2 * u ≤ Z) (hv : c^2 * v ≤ S^2) :
    |c^2 * a| ≤ bulkError J θ S Z := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg c)]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg c)).trans ?_
  have hθ : 0 ≤ θ := zero_le_one.trans ht.le
  unfold bulkError
  apply le_trans _ (add_le_add hu (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hv (show (0 : ℝ) ≤ 2 by norm_num))
      (mul_le_mul_of_nonneg_left hu (pow_nonneg hθ J))) (Real.exp_pos _).le))
  exact le_of_eq (by ring)

end TetrominoDeposition.Ordered

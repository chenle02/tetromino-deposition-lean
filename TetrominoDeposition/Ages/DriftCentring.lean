/-
Le Chen. A common deterministic drift for the two nearby scores. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.DriftBound
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

/-- Joining for the opposite sign supplies the missing upper bound. -/
lemma drift_add_bounds {q v : ℝ → ℝ} {r K : ℝ}
    (hsum : ∀ p ∈ Icc 0 r, |q p + v p| ≤ K)
    (hq : ∀ p s : ℝ, 0 ≤ p → 0 ≤ s → p+s ≤ r → q p + q s - K ≤ q (p+s))
    (hv : ∀ p s : ℝ, 0 ≤ p → 0 ≤ s → p+s ≤ r → v p + v s - K ≤ v (p+s))
    (p s : ℝ) (hp : 0 ≤ p) (hs : 0 ≤ s) (hps : p+s ≤ r) :
    -K ≤ q (p+s) - q p - q s ∧ q (p+s) - q p - q s ≤ 4*K := by
  have ha := abs_le.mp (hsum p ⟨hp, by linarith⟩)
  have hb := abs_le.mp (hsum s ⟨hs, by linarith⟩)
  have hc := abs_le.mp (hsum (p+s) ⟨add_nonneg hp hs, hps⟩)
  exact ⟨by linarith only [hq p s hp hs hps], by linarith only [ha, hb, hc, hv p s hp hs hps]⟩

/-- Centre the difference of the quantiles first, so the endpoint is exactly
zero. The bound on their sum then gives the two individual estimates. -/
theorem drift_centring {qp qm : ℝ → ℝ} {r l K : ℝ} (hr : 0 < r) (hl : 0 < l)
    (hsum : ∀ p ∈ Icc 0 r, |qp p + qm p| ≤ K)
    (hplus : ∀ p s : ℝ, 0 ≤ p → 0 ≤ s → p+s ≤ r → qp p + qp s - K ≤ qp (p+s))
    (hminus : ∀ p s : ℝ, 0 ≤ p → 0 ≤ s → p+s ≤ r → qm p + qm s - K ≤ qm (p+s))
    (bp : ∃ M : ℝ, ∀ p ∈ Icc 0 r, |qp p| ≤ M)
    (bm : ∃ M : ℝ, ∀ p ∈ Icc 0 r, |qm p| ≤ M) :
    let ξ := (qp r - qm r) / (2*l*r)
    (qp r = qm r → ξ = 0) ∧ ∀ p ∈ Icc 0 r,
      |qp p - l*ξ*p| ≤ 6*K ∧ |qm p + l*ξ*p| ≤ 6*K := by
  let ξ := (qp r - qm r) / (2*l*r)
  let f (p : ℝ) := qp p - qm p - 2*l*ξ*p
  have hf : f r = 0 := by
    have hξ : ξ * (2*l*r) = qp r - qm r :=
      div_mul_cancel₀ _ (mul_pos (mul_pos zero_lt_two hl) hr).ne'
    unfold f
    linarith only [hξ]
  have hb : ∃ M : ℝ, ∀ p ∈ Icc 0 r, |f p| ≤ M := by
    obtain ⟨A, hA⟩ := bp
    obtain ⟨B, hB⟩ := bm
    refine ⟨A + B + |2*l*ξ| * r, fun p hp => ?_⟩
    have ht : |2*l*ξ*p| ≤ |2*l*ξ| * r := by
      rw [abs_mul, abs_of_nonneg hp.1]
      exact mul_le_mul_of_nonneg_left hp.2 (abs_nonneg _)
    unfold f
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (hA p hp), abs_le.mp (hB p hp), abs_le.mp ht]
  have ha (p s : ℝ) (hp : 0 ≤ p) (hs : 0 ≤ s) (hps : p+s ≤ r) :
      |f (p+s) - f p - f s| ≤ 5*K := by
    have hrev : ∀ t ∈ Icc 0 r, |qm t + qp t| ≤ K := by
      intro t ht
      rw [add_comm]
      exact hsum t ht
    have h₁ := drift_add_bounds hsum hplus hminus p s hp hs hps
    have h₂ := drift_add_bounds hrev hminus hplus p s hp hs hps
    unfold f
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂]
  refine ⟨fun he => ?_, fun p hp => ?_⟩
  · simp only [he, sub_self, zero_div]
  · have hu := abs_le.mp (drift_zero_bound hr.le hf hb ha p hp)
    have hv := abs_le.mp (hsum p hp)
    unfold f at hu
    change |qp p - l*ξ*p| ≤ 6*K ∧ |qm p + l*ξ*p| ≤ 6*K
    rw [abs_le, abs_le]
    constructor <;> constructor <;> linarith only [hu, hv]

end TetrominoDeposition.Ages.Diagram

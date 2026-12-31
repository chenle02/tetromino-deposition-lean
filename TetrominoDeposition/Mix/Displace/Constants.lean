/-
Le Chen. L:mix-a7: the choice of the constants in the closing argument. All of
them are fixed before the fraction, the space and the age.
-/
module

public import TetrominoDeposition.Cell.FixedSecondClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix.Displace

/-- The bound for the first moment at one age, before the choice of ε and z. -/
def firstBound (Co CA M c C ε z A D : ℝ) : ℝ :=
  Co * √(2 * ((8 * z * M + 2) * D * A)) +
    2 * (4 * (5 + √(1536 * (2*C)) / c^2) * (M*D)) * √(2 * (2 * C * Real.exp (-(c * z)))) +
    2 * (CA * A / ε^3 + ε * (2 * (1 + 2*C/c^2) * (M*D)))

/-- The two parameters make the coefficient of the allowance D small. -/
lemma choose_small {Co CA M c C lam : ℝ} (hCo : 0 ≤ Co) (hCA : 0 ≤ CA) (hM : 0 < M) (hc : 0 < c)
    (hC : 0 < C) (hlam : 0 < lam) : ∃ ε z R : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ 1 ≤ z ∧ 0 ≤ R ∧
      ∀ A D : ℝ, 0 ≤ A → 0 ≤ D → firstBound Co CA M c C ε z A D ≤ D / (12 * lam) + R * A := by
  let b := 2 * (1 + 2*C/c^2) * M
  have hb : 0 < b := by positivity
  let ε := min (1/2) (1 / (72 * lam * b))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  let a := 5 + √(1536 * (2*C)) / c^2
  have ha : 0 < a := by positivity
  let q := 1 / (288 * lam * a * M)
  have hq : 0 < q := by positivity
  let z := max 1 (4 * C / (c * q^2))
  have hz : 1 ≤ z := le_max_left _ _
  have hz0 : 0 < z := by linarith only [hz]
  have hexp : √(2 * (2 * C * Real.exp (-(c * z)))) ≤ q := by
    rw [Real.sqrt_le_left hq.le]
    have h₁ := Cell.FixedSecond.exp_neg_le_inv (show 0 < c * z by positivity)
    have h₂ : 4 * C / (c * q^2) ≤ z := le_max_right _ _
    calc 2 * (2 * C * Real.exp (-(c * z))) ≤ 2 * (2 * C * (1 / (c * z))) := by gcongr
      _ = 4 * C / (c * z) := by ring
      _ ≤ q^2 := by
          rw [div_le_iff₀ (by positivity)] at h₂ ⊢
          linarith only [h₂]
  let B := 8 * z * M + 2
  have hB : 0 < B := by positivity
  let θ := 1 / (36 * lam)
  have hθ : 0 < θ := by positivity
  refine ⟨ε,z,Co^2 * B / θ + 2 * (CA / ε^3),hε,min_le_left _ _,hz,by positivity,
    fun A D hA hD => ?_⟩
  have h₁ : Co * √(2 * (B * D * A)) ≤ θ * D / 2 + Co^2 * B * A / θ := by
    have e : Co * √(2 * (B * D * A)) = √(Co^2 * (2 * (B * D * A))) := by
      rw [Real.sqrt_mul (sq_nonneg Co),Real.sqrt_sq hCo]
    rw [e,Real.sqrt_le_left (by positivity)]
    have h : (θ * D / 2) * (Co^2 * B * A / θ) = Co^2 * B * D * A / 2 := by field_simp
    nlinarith only [sq_nonneg (θ * D / 2 - Co^2 * B * A / θ),h]
  have h₂ : 2 * (4 * a * (M*D)) * √(2 * (2 * C * Real.exp (-(c * z)))) ≤ D / (36 * lam) := by
    refine (mul_le_mul_of_nonneg_left hexp (by positivity)).trans (le_of_eq ?_)
    simp only [q]
    field_simp
    ring
  have h₃ : 2 * (ε * (2 * (1 + 2*C/c^2) * (M*D))) ≤ D / (36 * lam) := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (1/2:ℝ) (1 / (72 * lam * b)))
      (show 0 ≤ 2 * (b * D) by positivity)
    calc 2 * (ε * (2 * (1 + 2*C/c^2) * (M*D))) = ε * (2 * (b * D)) := by simp only [b]; ring
      _ ≤ 1 / (72 * lam * b) * (2 * (b * D)) := h
      _ = _ := by field_simp; ring
  have h₄ : θ * D / 2 = D / (72 * lam) := by simp only [θ]; field_simp; ring
  have h₅ : D / (72 * lam) + D / (36 * lam) + D / (36 * lam) ≤ D / (12 * lam) := by
    have e : D / (12 * lam) - (D / (72 * lam) + D / (36 * lam) + D / (36 * lam)) =
        D / (72 * lam) := by field_simp; ring
    have : 0 ≤ D / (72 * lam) := by positivity
    linarith only [e,this]
  have e₁ : (Co^2 * B / θ + 2 * (CA / ε^3)) * A = Co^2 * B * A / θ + 2 * (CA * A / ε^3) := by ring
  change Co * √(2 * (B * D * A)) + 2 * (4 * a * (M*D)) * √(2 * (2 * C * Real.exp (-(c * z)))) +
    2 * (CA * A / ε^3 + ε * (2 * (1 + 2*C/c^2) * (M*D))) ≤ _
  rw [e₁]
  linarith only [h₁,h₂,h₃,h₄,h₅]

/-- A tail beyond one threshold holds for all positive z with a larger constant. -/
lemma tail_all {p c C L z : ℝ} (hp : p ≤ 1) (hc : 0 < c)
    (hC : 0 ≤ C) (h : 1 ≤ z / L → p ≤ C * Real.exp (-(c * (z / L)))) :
    p ≤ (C + Real.exp c) * Real.exp (-(c / L * z)) := by
  have e : c * (z / L) = c / L * z := by ring
  rw [← e,add_mul]
  rcases le_or_gt 1 (z / L) with hz | hz
  · have : 0 ≤ Real.exp c * Real.exp (-(c * (z / L))) := by positivity
    linarith only [h hz,this]
  · rw [← Real.exp_add]
    have h₁ : 1 ≤ Real.exp (c + -(c * (z / L))) := Real.one_le_exp (by nlinarith only [hz,hc])
    have h₂ : 0 ≤ C * Real.exp (-(c * (z / L))) := by positivity
    linarith only [hp,h₁,h₂]

end TetrominoDeposition.Mix.Displace

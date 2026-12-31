/-
Le Chen. Towards L:mix-a38: the dual cost has one shape for all
fractions, up to the velocity of a fixed age, and the velocities that occur are below a third
of that velocity. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.TiltedParts
public import TetrominoDeposition.Mix.TiltedBound
import TetrominoDeposition.Speed.StrictClauses

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.TiltedParts

open Ages (Diagram)

/-- One shape for all diagrams. The base ages are common, their velocities are not. -/
theorem shape_exists.{v} (hS : UniformScale.{v}) (hU : UniformDualCost.{v}) :
    ∃ C₁ θ₁ t₁ : ℝ, 1 ≤ C₁ ∧ 0 < θ₁ ∧ 1 ≤ t₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t : ℝ), t₁ ≤ t →
        (∃ A, IsScale X t A) ∧
        ∀ A, IsScale X t A → 0 < A ^ 2 / t ∧ Shape X.speed (A ^ 2 / t) C₁ θ₁ := by
  obtain ⟨_, _, s₀, _, _, _, hS⟩ := hS
  obtain ⟨⟨_, C, a, h, t₀, _, hC, ha, hh, ht₀, hU⟩, _⟩ := hU
  have hp : (1:ℝ) ≤ 3 ^ h := Real.one_le_rpow (by norm_num) hh.le
  refine ⟨C * 3 ^ h, a, max s₀ t₀, one_le_mul_of_one_le_of_one_le hC hp, ha,
    ht₀.trans (le_max_right _ _), fun S _ X t ht₁ =>
    ⟨(hS S X _ ((le_max_left _ _).trans ht₁)).1.exists, ?_⟩⟩
  have ht₂ : t₀ ≤ t := (le_max_right _ _).trans ht₁
  intro A hA
  have hA0 : 0 < A := by linarith [hA.1]
  have ht : 0 < t := by linarith
  have hV : 0 < A ^ 2 / t := by positivity
  obtain ⟨-, hb, hj, hl⟩ := hU S X _ A ht₂ hA
  refine ⟨hV, fun p => sub_nonneg.2 (TiltedBound.speed_min X p), fun p => ?_, fun q hq hqV =>
    hb q (by rwa [abs_of_nonneg hq]), fun q hq hqV => hj 3 q (by norm_num) hq hqV,
    fun l q hl₀ hl₁ hq hqV => ?_⟩
  · rcases abs_choice p with e | e
    · rw [e]
    · rw [e, Shells.Variables.kappa, Speed.speed_even X p, Shells.Variables.kappa]
  · have h₁ := hl l q hl₀ hl₁ hq hqV
    have h₂ := Shells.Dual.phi_nonneg (hb q (by rwa [abs_of_pos hq]))
    refine h₁.trans (mul_le_mul_of_nonneg_right ?_ h₂)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) hp) (by positivity)

/-- The velocity of the age r is small against that of the base age, uniformly in the fraction. -/
theorem velocity_small.{v} (hW : UniformPowerRatio.{v}) (t₁ : ℝ) (ht₁ : 1 ≤ t₁) :
    ∃ t₂ : ℝ, 1 ≤ t₂ ∧ t₁ ≤ t₂ ∧ ∀ δ : ℝ, 0 < δ → ∃ r₀ : ℝ, t₂ ≤ r₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A B : ℝ), r₀ ≤ r →
        IsScale X t₂ B → IsScale X r A → A ^ 2 / r ≤ δ * (B ^ 2 / t₂) := by
  obtain ⟨_, b, R, t₀, _, _, hb, hR, ht₀, hW⟩ := hW
  refine ⟨max t₀ t₁, ht₁.trans (le_max_right _ _), le_max_right _ _, fun δ hδ => ?_⟩
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : ℝ, t₂ = max t₀ t₁ := ⟨_, rfl⟩
  rw [← ht₂]
  have h0 : t₀ ≤ t₂ := by rw [ht₂]; exact le_max_left _ _
  have hp : 0 < t₂ := by linarith
  have hR0 : 0 < R := by linarith
  have he : 0 < 1 - 2 * b := by linarith
  -- x^(2b-1) R² ≤ δ from x = (R²/δ)^(1/(1-2b)) on
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = max 1 ((R ^ 2 / δ) ^ (1 - 2 * b)⁻¹) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x₀ := by rw [hx₀]; exact le_max_left _ _
  refine ⟨t₂ * x₀, le_mul_of_one_le_right hp.le hx1, fun S _ X r A B hr hB hA => ?_⟩
  have hx : x₀ ≤ r / t₂ := by rw [le_div_iff₀ hp]; linarith
  have hx0 : 0 < r / t₂ := by linarith
  have hr0 : 0 < r := by rw [← div_mul_cancel₀ r hp.ne']; positivity
  have hrt : t₂ ≤ r := by rw [← one_mul t₂, ← le_div_iff₀ hp]; linarith
  have hB0 : 0 < B := by linarith [hB.1]
  have hA0 : 0 < A := by linarith [hA.1]
  have h₁ := (hW S X t₂ r B A h0 hrt hB hA).2.1
  have h₂ : R ^ 2 / δ ≤ (r / t₂) ^ (1 - 2 * b) := by
    have h₃ : (R ^ 2 / δ) ^ (1 - 2 * b)⁻¹ ≤ r / t₂ :=
      (by rw [hx₀]; exact le_max_right _ _ : _ ≤ x₀).trans hx
    have h₄ := Real.rpow_le_rpow (by positivity) h₃ he.le
    rwa [Real.rpow_inv_rpow (by positivity) he.ne'] at h₄
  have h₃ : (r / t₂) ^ (1 - 2 * b) * ((r / t₂) ^ b) ^ 2 = r / t₂ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    norm_num
    rw [show 1 - 2 * b + b * 2 = 1 by ring, Real.rpow_one]
  have h₄ : R ^ 2 * ((r / t₂) ^ b) ^ 2 ≤ δ * (r / t₂) := by
    rw [div_le_iff₀ hδ] at h₂
    calc _ ≤ (r / t₂) ^ (1 - 2 * b) * δ * ((r / t₂) ^ b) ^ 2 := by gcongr
      _ = δ * ((r / t₂) ^ (1 - 2 * b) * ((r / t₂) ^ b) ^ 2) := by ring
      _ = _ := by rw [h₃]
  have h₅ : (A / B) ^ 2 ≤ δ * (r / t₂) := by
    calc _ ≤ (R * (r / t₂) ^ b) ^ 2 := by gcongr
      _ = R ^ 2 * ((r / t₂) ^ b) ^ 2 := by ring
      _ ≤ _ := h₄
  rw [div_le_iff₀ hr0]
  have h₆ : A ^ 2 = (A / B) ^ 2 * B ^ 2 := by field_simp
  rw [h₆]
  calc _ ≤ δ * (r / t₂) * B ^ 2 := by gcongr
    _ = _ := by field_simp

end TetrominoDeposition.Mix.TiltedParts

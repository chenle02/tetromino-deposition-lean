/-
Le Chen. The constants of the parts between used launches, with a bound on the number of
panels of a short part that is chosen before the number K of panels. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Sizes

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Shells.Lines

open Variables (Scales)

variable {S : Scales} {v : ℝ → ℝ} {d : ℝ}

/-- The constants of the parts between used launches, with θ below a given bound: with s₀ the whole saving in units
b(r), all three conditions of old_dear hold for large K and then for all large r. -/
theorem constants_below (hS : S.Physical v) (hd : 0 < d) (hd' : d ≤ 1) {M δ F : ℝ} (hM : 0 ≤ M)
    (hδ : 0 < δ) (hF : 0 < F) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ∃ β θ : ℝ, 0 < β ∧ 0 < θ ∧ θ ≤ θ₀ ∧ ∀ (m : ℕ) (C : ℝ),
      ∀ᶠ K : ℕ in atTop, 0 < K ∧ ∀ r : ℝ, S.t₀ ≤ d*r/K → ∀ R₁ : ℝ, 1 ≤ R₁ →
        R₁ ≤ C*(1+Real.log (2*K))^m → ∀ s₀ : ℝ, 4*R₁*S.B (d*r/K)*K = s₀*S.B r →
          M+1+s₀/K ≤ s₀*θ ∧ M+1+s₀/K ≤ δ/(2*F*β) ∧
          ∀ j : ℝ, 0 ≤ j → j < θ*K → S.B ((j+1)*(d*r/K)) ≤ β*S.B r := by
  have hβ : 0 < δ/(2*F*(M+2)) := by positivity
  obtain ⟨θ₁,hθ₁,-,hsc₁⟩ := short_scale hS hβ
  obtain ⟨θ,hθ,hle,hle₁⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ θ₀ ∧ θ ≤ θ₁ :=
    ⟨min θ₀ θ₁,lt_min hθ₀ hθ₁,min_le_left _ _,min_le_right _ _⟩
  refine ⟨_,θ,hβ,hθ,hle,fun m C => ?_⟩
  have hsq : ∀ᶠ K : ℕ in atTop, ((M+2)/θ)^2/d ≤ (K:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have hin : ∀ᶠ K : ℕ in atTop, 1/θ ≤ (K:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [panel_small hS hd hd' m C (show (0:ℝ) < 1/4 by norm_num),hsq,hin]
    with K hK hK₁ hK₂
  refine ⟨hK.1,fun r hr R₁ hR₁ hRC s₀ hs₀ => ?_⟩
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK.1
  have hs := hS.t₀_pos.trans_le hr
  have hBs := hS.pos _ hs
  have hdr : 0 < d*r := by
    have := mul_pos hs hk
    rwa [div_mul_cancel₀ _ hk.ne'] at this
  have hr₀ : 0 < r := (mul_pos_iff_of_pos_left hd).1 hdr
  have hBr := hS.pos r hr₀
  have h₁ : s₀/K ≤ 1 := by
    have h₂ := (mul_le_mul_of_nonneg_right hRC hBs.le).trans (hK.2 r hr)
    rw [div_le_one hk]
    refine le_of_mul_le_mul_right ?_ hBr
    rw [← hs₀]
    have h₃ := mul_le_mul_of_nonneg_right h₂ hk.le
    linarith
  have h₂ : M+2 ≤ s₀*θ := by
    have h₃ := saving_large hS hd hd' hK.1 hr
    have h₄ : (M+2)/θ ≤ Real.sqrt (d*K) := by
      refine Real.le_sqrt_of_sq_le ?_
      rwa [div_le_iff₀ hd,mul_comm] at hK₁
    have h₅ : (M+2)/θ*S.B r ≤ s₀*S.B r := by
      rw [← hs₀]
      have h₆ := mul_le_mul_of_nonneg_right h₄ hBr.le
      have h₇ : 1*(K*S.B (d*r/K)) ≤ 4*R₁*(K*S.B (d*r/K)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    exact (div_le_iff₀ hθ).mp (le_of_mul_le_mul_right h₅ hBr)
  refine ⟨by linarith,?_,fun j hj hjK => ?_⟩
  · have : δ/(2*F*(δ/(2*F*(M+2)))) = M+2 := by field_simp
    rw [this]
    linarith
  · refine hsc₁ r _ ?_ (le_trans (b := 2*θ*r) ?_ (by gcongr))
    · exact hr.trans (le_mul_of_one_le_left hs.le (by linarith))
    · have h₃ : 1 ≤ θ*K := by rwa [div_le_iff₀ hθ,mul_comm] at hK₂
      calc (j+1)*(d*r/K) ≤ 2*(θ*K)*(d*r/K) := by gcongr; linarith
        _ = 2*θ*(d*r) := by field_simp
        _ ≤ 2*θ*r := by gcongr; exact mul_le_of_le_one_left hr₀.le hd'

end TetrominoDeposition.Shells.Lines

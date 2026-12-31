/-
Le Chen. The order of the constants. After the bound M come β and θ, then the number K of
panels, then r. The saving R₁ of a panel is at most a power of log(2K). Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Count

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Shells.Lines

open Variables (Scales)

variable {S : Scales} {v : ℝ → ℝ} {d : ℝ}

/-- K panels save at least √(d K) b(r) in units of the panel saving. -/
theorem saving_large (hS : S.Physical v) (hd : 0 < d) (hd' : d ≤ 1) {K : ℕ} (hK : 0 < K)
    {r : ℝ} (hr : S.t₀ ≤ d*r/K) : Real.sqrt (d*K)*S.B r ≤ K*S.B (d*r/K) := by
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hk₁ : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hs := hS.t₀_pos.trans_le hr
  have hdr : 0 < d*r := by
    have := mul_pos hs hk
    rwa [div_mul_cancel₀ _ hk.ne'] at this
  have hr₀ : 0 < r := (mul_pos_iff_of_pos_left hd).1 hdr
  have hle : d*r/K ≤ r := (div_le_self hdr.le hk₁).trans (mul_le_of_le_one_left hr₀.le hd')
  have hB := hS.pos _ hs
  have h := (hS.ratios _ _ hr hle).2.2
  rw [div_le_iff₀ hB,show r/(d*r/K) = K/d by field_simp] at h
  have hq : Real.sqrt (d*K)*Real.sqrt (K/d) = K := by
    rw [← Real.sqrt_mul (by positivity),show d*K*(K/d) = (K:ℝ)*K by field_simp,
      Real.sqrt_mul_self hk.le]
  calc Real.sqrt (d*K)*S.B r ≤ Real.sqrt (d*K)*(Real.sqrt (K/d)*S.B (d*r/K)) :=
        mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = K*S.B (d*r/K) := by rw [← mul_assoc,hq]

/-- A short time has a small scale. -/
theorem short_scale (hS : S.Physical v) {β : ℝ} (hβ : 0 < β) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/2 ∧ ∀ r T : ℝ, S.t₀ ≤ T → T ≤ 2*θ*r → S.B T ≤ β*S.B r := by
  have hR := hS.R_pos
  have hq : 0 < β/S.R := div_pos hβ hR
  refine ⟨min (1/2) ((β/S.R)^(1/S.a)/2),lt_min (by norm_num) (by positivity),min_le_left _ _,
    fun r T hT hTr => ?_⟩
  set θ := min (1/2) ((β/S.R)^(1/S.a)/2)
  have hθ₁ : 2*θ ≤ 1 := by linarith [min_le_left (1/2) ((β/S.R)^(1/S.a)/2)]
  have hθ₂ : 2*θ ≤ (β/S.R)^(1/S.a) := by linarith [min_le_right (1/2) ((β/S.R)^(1/S.a)/2)]
  have hT₀ := hS.t₀_pos.trans_le hT
  have hθ₀ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hr₀ : 0 < r := by
    by_contra! h
    exact (hT₀.trans_le hTr).not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
  have hle : T ≤ r := hTr.trans (mul_le_of_le_one_left hr₀.le hθ₁)
  have h := hS.lowerRatio hT hle
  have hB := hS.pos T hT₀
  have hp : S.R/β ≤ (r/T)^S.a := by
    have h₁ : ((β/S.R)^(1/S.a))⁻¹ ≤ r/T := by
      rw [inv_le_comm₀ (by positivity) (by positivity),inv_div,div_le_iff₀ hr₀]
      exact hTr.trans (mul_le_mul_of_nonneg_right hθ₂ hr₀.le)
    have h₂ := Real.rpow_le_rpow (by positivity) h₁ hS.a_pos.le
    rwa [Real.inv_rpow (by positivity),← Real.rpow_mul hq.le,one_div_mul_cancel hS.a_pos.ne',
      Real.rpow_one,inv_div] at h₂
  have h₃ := (mul_le_mul_of_nonneg_right hp hB.le).trans h
  have h₄ := mul_le_mul_of_nonneg_left h₃ (div_pos hβ hR).le
  have e₁ : β/S.R*(S.R/β*S.B T) = S.B T := by field_simp
  have e₂ : β/S.R*(S.R*S.B r) = β*S.B r := by field_simp
  linarith

/-- The constants of the parts between used launches: with s₀ the whole saving in units
b(r), all three conditions of old_dear hold for large K and then for all large r. -/
theorem constants (hS : S.Physical v) (hd : 0 < d) (hd' : d ≤ 1) {M δ F : ℝ} (hM : 0 ≤ M)
    (hδ : 0 < δ) (hF : 0 < F) : ∃ β θ : ℝ, 0 < β ∧ 0 < θ ∧ ∀ (m : ℕ) (C : ℝ),
      ∀ᶠ K : ℕ in atTop, 0 < K ∧ ∀ r : ℝ, S.t₀ ≤ d*r/K → ∀ R₁ : ℝ, 1 ≤ R₁ →
        R₁ ≤ C*(1+Real.log (2*K))^m → ∀ s₀ : ℝ, 4*R₁*S.B (d*r/K)*K = s₀*S.B r →
          M+1+s₀/K ≤ s₀*θ ∧ M+1+s₀/K ≤ δ/(2*F*β) ∧
          ∀ j : ℝ, 0 ≤ j → j < θ*K → S.B ((j+1)*(d*r/K)) ≤ β*S.B r := by
  have hβ : 0 < δ/(2*F*(M+2)) := by positivity
  obtain ⟨θ,hθ,-,hsc⟩ := short_scale hS hβ
  refine ⟨_,θ,hβ,hθ,fun m C => ?_⟩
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
  · refine hsc r _ ?_ ?_
    · exact hr.trans (le_mul_of_one_le_left hs.le (by linarith))
    · have h₃ : 1 ≤ θ*K := by rwa [div_le_iff₀ hθ,mul_comm] at hK₂
      calc (j+1)*(d*r/K) ≤ 2*(θ*K)*(d*r/K) := by gcongr; linarith
        _ = 2*θ*(d*r) := by field_simp
        _ ≤ 2*θ*r := by gcongr; exact mul_le_of_le_one_left hr₀.le hd'

end TetrominoDeposition.Shells.Lines

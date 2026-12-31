/-
Le Chen. The choice of the gain b, the width w and the slab length at an allowance h. Book,
Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SlabTarget

@[expose] public section

open Set

namespace TetrominoDeposition.Cell

open Rate

namespace Slab

/-- For powers D and ρ there is one η. For all L and K and all large h there is a
gain b at which doubling costs at most eight times, with K b^(−D) ≤ √h, such that
every width and every unit of length below K b^(−D) has a multiple of the unit
satisfying all the bounds on the lengths. -/
theorem lengths_exist {I : ℝ → ℝ} {σ c C D ρ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hc : 0 < c)
    (hC : 0 < C) (hP : PowerBounds I σ c C) (hI : Doubling I) (hD : 0 < D) (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ L K : ℝ, 1 ≤ L → 1 ≤ K → ∃ C' H : ℝ, 1 ≤ C' ∧ 1 ≤ H ∧
      ∀ h : ℝ, H ≤ h → ∃ b : ℝ, 0 < b ∧ b ≤ 1/2 ∧ I (2*b) ≤ 8 * I b ∧
        K * b^(-D) ≤ h^(1/2 : ℝ) ∧
        ∀ w l₀ : ℕ, 1 ≤ w → 1 ≤ l₀ → (w:ℝ) ≤ K * b^(-D) → (l₀:ℝ) ≤ K * b^(-D) →
          ∃ m : ℕ, 1 ≤ m ∧ Lengths I ρ η L C' h b w (m * l₀) := by
  obtain ⟨y₀,hy₀,hy₁,hdb⟩ := hI
  let θ := min (ρ/4) (1/(16*(D+1)))
  have θ0 : 0 < θ := lt_min (by linarith) (by positivity)
  have θρ : 4*θ ≤ ρ := by have : θ ≤ ρ/4 := min_le_left _ _; linarith
  have θD : θ * (16*(D+1)) ≤ 1 := by
    have : θ ≤ 1/(16*(D+1)) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have θ1 : 16*θ ≤ 1 := by nlinarith
  have θ2 : 4*θ*D ≤ 1/4 := by nlinarith
  refine ⟨θ*σ,by positivity,by nlinarith,fun L K hL hK => ?_⟩
  refine ⟨2*L*C + 1,max (max 4 (K^4)) (max (c⁻¹^4) (y₀⁻¹^(1/θ))),
    by nlinarith [mul_pos (by linarith : (0:ℝ) < L) hC],
    le_max_of_le_left (le_max_of_le_left (by norm_num)),fun h hh => ?_⟩
  have h4 : 4 ≤ h := (le_max_left _ _).trans ((le_max_left _ _).trans hh)
  have hK4 : K^4 ≤ h := (le_max_right _ _).trans ((le_max_left _ _).trans hh)
  have hc4 : c⁻¹^4 ≤ h := (le_max_left _ _).trans ((le_max_right _ _).trans hh)
  have hyh : y₀⁻¹^(1/θ) ≤ h := (le_max_right _ _).trans ((le_max_right _ _).trans hh)
  have h0 : 0 < h := by linarith
  have h1 : 1 ≤ h := by linarith
  have root : ∀ a : ℝ, 0 ≤ a → a^4 ≤ h → a ≤ h^(1/4 : ℝ) := by
    intro a ha hah
    have := Real.rpow_le_rpow (by positivity) hah (show (0:ℝ) ≤ 1/4 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul ha, show ((4:ℕ):ℝ) * (1/4) = 1 by norm_num,
      Real.rpow_one] at this
  have half : h^(1/4 : ℝ) * h^(1/4 : ℝ) = h^(1/2 : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  have hhalf : h^(1/2 : ℝ) * h^(1/2 : ℝ) = h := by
    rw [← Real.rpow_add h0]; norm_num
  have two : 2 ≤ h^(1/2 : ℝ) := by
    by_contra g
    have p : 0 < h^(1/2 : ℝ) := Real.rpow_pos_of_pos h0 _
    nlinarith
  have hy : h^(-θ) ≤ y₀ := by
    have g := Real.rpow_le_rpow (by positivity) hyh θ0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel θ0.ne', Real.rpow_one] at g
    rw [Real.rpow_neg h0.le]
    exact inv_le_of_inv_le₀ hy₀ g
  obtain ⟨b,hb₁,hb₂,hb₃⟩ := hdb (h^(-θ)) (Real.rpow_pos_of_pos h0 _) hy
  have hb4 : h^(-(4*θ)) ≤ b := by
    refine le_of_eq_of_le ?_ hb₁
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; congr 1; push_cast; ring
  have b0 : 0 < b := (Real.rpow_pos_of_pos h0 _).trans_le hb4
  have bh : b ≤ 1/2 := hb₂.trans (hy.trans hy₁)
  have bD : b^(-D) ≤ h^(1/4 : ℝ) := by
    calc b^(-D) ≤ (h^(-(4*θ)))^(-D) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h0 _) hb4 (by linarith)
      _ = h^(4*θ*D) := by rw [← Real.rpow_mul h0.le]; congr 1; ring
      _ ≤ h^(1/4 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 θ2
  have KD : K * b^(-D) ≤ h^(1/2 : ℝ) := by
    rw [← half]
    exact mul_le_mul (root K (by linarith) hK4) bD (Real.rpow_nonneg b0.le _) (by positivity)
  refine ⟨b,b0,bh,hb₃,KD,fun w l₀ hw hl hwK hlK => ?_⟩
  have l0 : (1:ℝ) ≤ l₀ := by exact_mod_cast hl
  have hbl : 0 < b * l₀ := by positivity
  have Lh : h ≤ L * h := le_mul_of_one_le_left h0.le hL
  have hble : b * l₀ ≤ L * h := by nlinarith [hlK.trans KD]
  let m := ⌈L * h / (b * l₀)⌉₊
  have m1 : L * h ≤ m * (b * l₀) := by
    rw [← div_le_iff₀ hbl]; exact Nat.le_ceil _
  have m2 : (m:ℝ) * (b * l₀) ≤ 2 * L * h := by
    have g := (Nat.ceil_lt_add_one (show 0 ≤ L * h / (b * l₀) by positivity)).le
    have := mul_le_mul_of_nonneg_right g hbl.le
    rw [add_mul, div_mul_cancel₀ _ hbl.ne'] at this
    change (m:ℝ) * (b * l₀) ≤ _ at this
    linarith
  have m0 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun g => by
    rw [g] at m1; push_cast at m1; linarith
  have e : ((m * l₀ : ℕ) : ℝ) = m * l₀ := by push_cast; ring
  have len : (0:ℝ) < m * l₀ := by have : (1:ℝ) ≤ m := by exact_mod_cast m0
                                  positivity
  have g₁ : L * h ≤ b * (m * l₀) := by linarith
  have g₂ : b * (m * l₀) ≤ 2 * L * h := by linarith
  obtain ⟨i₁,i₂⟩ := hP b b0 (by linarith)
  refine ⟨m,m0,b0,bh,(Real.rpow_le_rpow_of_exponent_le h1 (by linarith)).trans hb4,hw,
    by nlinarith [hwK.trans KD],Nat.mul_pos m0 hl,?_,?_,?_,?_⟩ <;> rw [e]
  · exact g₁
  · exact g₂
  · have q₁ : h^(3/4 : ℝ) ≤ b * h := by
      calc h^(3/4 : ℝ) ≤ h^(-(4*θ) + 1) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
        _ = h^(-(4*θ)) * h := by rw [Real.rpow_add h0, Real.rpow_one]
        _ ≤ b * h := mul_le_mul_of_nonneg_right hb4 h0.le
    have q₂ : 1 ≤ c * h^(1/4 : ℝ) := by
      have := mul_le_mul_of_nonneg_left (root c⁻¹ (by positivity) hc4) hc.le
      rwa [mul_inv_cancel₀ hc.ne'] at this
    have q₃ : h^(1/2 : ℝ) * h^(1/4 : ℝ) = h^(3/4 : ℝ) := by
      rw [← Real.rpow_add h0]; norm_num
    calc h^(1/2 : ℝ) ≤ h^(1/2 : ℝ) * (c * h^(1/4 : ℝ)) :=
          le_mul_of_one_le_right (by positivity) q₂
      _ = c * h^(3/4 : ℝ) := by rw [← q₃]; ring
      _ ≤ c * (b * (b * (m * l₀))) := by
          refine mul_le_mul_of_nonneg_left (q₁.trans ?_) hc.le
          exact mul_le_mul_of_nonneg_left (Lh.trans g₁) b0.le
      _ = m * l₀ * (c * b^2) := by ring
      _ ≤ m * l₀ * I b := mul_le_mul_of_nonneg_left i₁ len.le
  · have q₁ : b^σ ≤ h^(-(θ*σ)) := by
      refine (Real.rpow_le_rpow b0.le hb₂ hσ.le).trans_eq ?_
      rw [← Real.rpow_mul h0.le]; congr 1; ring
    calc (m:ℝ) * l₀ * I b ≤ m * l₀ * (C * b^(1+σ)) := mul_le_mul_of_nonneg_left i₂ len.le
      _ = C * (b * (m * l₀)) * b^σ := by rw [Real.rpow_add b0, Real.rpow_one]; ring
      _ ≤ C * (2 * L * h) * h^(-(θ*σ)) := by gcongr
      _ = 2 * L * C * h^(1-θ*σ) := by
          rw [sub_eq_add_neg, Real.rpow_add h0, Real.rpow_one]; ring
      _ ≤ (2 * L * C + 1) * h^(1-θ*σ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Slab

end TetrominoDeposition.Cell

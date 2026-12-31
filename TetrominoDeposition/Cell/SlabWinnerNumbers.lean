/-
Le Chen. The number of slabs and the bounds that the path part asks for, from the lengths of
one slab. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SlabTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell.Slab

/-- The lower bound on a power of the small number b/10^5. -/
lemma power_low {b h ρ D : ℝ} (hh : 1 ≤ h) (hD : 0 < D) (hρ : ρ * D ≤ 1/2) (hb : h^(-ρ) ≤ b) :
    ((10^5 : ℝ))^(-D) * h^(-(1/2) : ℝ) ≤ (b / 10^5)^D := by
  have h0 : 0 < h := by linarith
  have e : (h^(-ρ) / 10^5)^D = ((10^5 : ℝ))^(-D) * h^(-(ρ*D)) := by
    rw [Real.div_rpow (Real.rpow_pos_of_pos h0 _).le (by positivity), ← Real.rpow_mul h0.le,
      Real.rpow_neg (by positivity : (0:ℝ) ≤ 10^5), neg_mul, div_eq_mul_inv, mul_comm]
  calc ((10^5 : ℝ))^(-D) * h^(-(1/2) : ℝ) ≤ ((10^5 : ℝ))^(-D) * h^(-(ρ*D)) := by
        gcongr
    _ = (h^(-ρ) / 10^5)^D := e.symm
    _ ≤ (b / 10^5)^D := by
        have := (Real.rpow_pos_of_pos h0 (-ρ)).le
        gcongr

/-- The slabs k and all the bounds, for h large. Here m bounds the power of the
small number from below. -/
theorem slab_count {om P m Cp L : ℝ} (hom : 0 < om) (hom1 : om < 1) (hP : 2 ≤ P)
    (hPo : 1 ≤ P * om) (hm : 0 < m) (hCp : 1 ≤ Cp) (hL : 1 ≤ L) :
    ∃ H : ℝ, 10 ≤ H ∧ ∀ (h b d : ℝ) (ℓ : ℕ), H ≤ h → 0 < b → b ≤ 1/2 → h^(-(1/4) : ℝ) ≤ b →
      1 ≤ ℓ → L * h ≤ b * ℓ → b * ℓ ≤ 2 * L * h → m * h^(-(1/2) : ℝ) ≤ d →
      ∃ k : ℕ, 1 ≤ k ∧ h ≤ k * ℓ ∧ (k:ℝ) * ℓ + (3*h+5) ≤ h^(P+1) ∧ Cp * h ≤ d * (k * ℓ) ∧
        Cp * Real.log (2 + k * ℓ) ≤ d * ℓ ∧
        ∀ Y : ℝ, (k:ℝ) * ℓ ≤ Y → m * Y^(1-om) ≤ d * Y^(1-om/2) := by
  let T := 10 + 2*L + Cp/m + 4*Cp*(P+1)/m
  have hT1 : 0 ≤ Cp/m := by positivity
  have hT2 : 0 ≤ 4*Cp*(P+1)/m := by positivity
  have hT : 10 ≤ T := by simp only [T]; linarith
  refine ⟨T^4,hT.trans (le_self_pow₀ (by linarith) (by norm_num)),?_⟩
  intro h b d ℓ hh hb hb1 hbl hℓ h₁ h₂ hd
  have h0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  let u := h^(1/4 : ℝ)
  have hu4 : u^4 = h := by
    simp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  have hu2 : u^2 = h^(1/2 : ℝ) := by
    simp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  have u0 : 0 < u := Real.rpow_pos_of_pos h0 _
  have hTu : T ≤ u := by
    by_contra g
    have := pow_lt_pow_left₀ (not_le.1 g) u0.le (n := 4) (by norm_num)
    linarith
  have u10 : 10 ≤ u := hT.trans hTu
  have u2L : 2*L ≤ u := by simp only [T] at hTu; linarith
  have uC : Cp ≤ m*u := by
    have : Cp/m ≤ u := by simp only [T] at hTu; linarith
    rw [div_le_iff₀ hm] at this; linarith
  have uC' : 4*Cp*(P+1) ≤ m*u := by
    have : 4*Cp*(P+1)/m ≤ u := by simp only [T] at hTu; linarith
    rw [div_le_iff₀ hm] at this; linarith
  have hh1 : 1 ≤ h := by rw [← hu4]; exact one_le_pow₀ (by linarith)
  have hh10 : 10 ≤ h := by
    rw [← hu4]; exact u10.trans (le_self_pow₀ (by linarith) (by norm_num))
  have ℓ0 : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  -- the length of a slab
  have hℓh : h ≤ ℓ := by
    have : b*ℓ ≤ 1*ℓ := by gcongr; linarith
    have : 1*h ≤ L*h := by gcongr
    linarith
  have hbu : 1 ≤ b*u := by
    have e : h^(-(1/4) : ℝ) * u = 1 := by
      simp only [u]; rw [← Real.rpow_add h0]; norm_num
    rw [← e]; gcongr
  have hP2 : h^2 ≤ h^P := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hh1 (by exact_mod_cast hP)
  have hℓP : (ℓ:ℝ) ≤ h^P := by
    refine le_trans ?_ hP2
    calc (ℓ:ℝ) ≤ (b*u)*ℓ := le_mul_of_one_le_left ℓ0.le hbu
      _ = (b*ℓ)*u := by ring
      _ ≤ (2*L*h)*u := by gcongr
      _ ≤ (u*h)*u := by gcongr
      _ = u^2*h := by ring
      _ ≤ u^4*h := by gcongr <;> linarith
      _ = h^2 := by rw [hu4]; ring
  have hhP : h ≤ h^P := hℓh.trans hℓP
  -- the number of slabs
  let k := ⌈h^P/ℓ⌉₊
  have k₁ : h^P ≤ k*ℓ := (div_le_iff₀ ℓ0).1 (Nat.le_ceil _)
  have k₂ : (k:ℝ)*ℓ ≤ 2*h^P := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ h^P/ℓ by positivity)).le
    have := mul_le_mul_of_nonneg_right this ℓ0.le
    rw [add_mul, div_mul_cancel₀ _ ℓ0.ne', one_mul] at this
    linarith
  have hPs : h^(P+1) = h^P*h := by rw [Real.rpow_add h0, Real.rpow_one]
  have ten : 10*h^P ≤ h^(P+1) := by
    rw [hPs, mul_comm]; gcongr
  have hd0 : m ≤ d*u^2 := by
    have e : h^(-(1/2) : ℝ) * u^2 = 1 := by rw [hu2, ← Real.rpow_add h0]; norm_num
    calc m = m*h^(-(1/2) : ℝ)*u^2 := by rw [mul_assoc, e, mul_one]
      _ ≤ d*u^2 := by gcongr
  have d0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  refine ⟨k,Nat.ceil_pos.2 (by positivity),hhP.trans k₁,by linarith,?_,?_,fun Y hY => ?_⟩
  · calc Cp*h ≤ (m*u)*h := by gcongr
      _ ≤ (d*u^2*u)*h := by gcongr
      _ = d*(u^3*h) := by ring
      _ ≤ d*(u^4*h) := by gcongr <;> linarith
      _ = d*h^2 := by rw [hu4]; ring
      _ ≤ d*(k*ℓ) := by gcongr; exact hP2.trans k₁
  · have g₁ : Real.log (2+k*ℓ) ≤ 4*(P+1)*u := by
      calc Real.log (2+k*ℓ) ≤ Real.log (h^(P+1)) := by
            refine Real.log_le_log (by positivity) ?_
            linarith
        _ = (P+1)*(4*Real.log u) := by
            rw [Real.log_rpow h0, ← hu4, Real.log_pow]; norm_num
        _ ≤ (P+1)*(4*u) := by
            gcongr; linarith [Real.log_le_sub_one_of_pos u0]
        _ = _ := by ring
    calc Cp*Real.log (2+k*ℓ) ≤ Cp*(4*(P+1)*u) := by gcongr
      _ = 4*Cp*(P+1)*u := by ring
      _ ≤ (m*u)*u := by gcongr
      _ ≤ (d*u^2*u)*u := by gcongr
      _ = d*u^4 := by ring
      _ ≤ d*ℓ := by rw [hu4]; gcongr
  · have hY1 : h^P ≤ Y := k₁.trans hY
    have hP0 : 0 < h^P := Real.rpow_pos_of_pos h0 _
    have Y0 : 0 < Y := hP0.trans_le hY1
    have g₁ : u^2 ≤ Y^(om/2) := by
      calc u^2 = h^(1/2 : ℝ) := hu2
        _ ≤ h^(P*(om/2)) := Real.rpow_le_rpow_of_exponent_le hh1 (by linarith)
        _ = (h^P)^(om/2) := Real.rpow_mul h0.le _ _
        _ ≤ Y^(om/2) := Real.rpow_le_rpow hP0.le hY1 (by linarith)
    have e : Y^(1-om/2) = Y^(om/2)*Y^(1-om) := by
      rw [← Real.rpow_add Y0]; congr 1; ring
    rw [e, ← mul_assoc]
    have := Real.rpow_nonneg Y0.le (1-om)
    gcongr
    exact hd0.trans (by gcongr)

end TetrominoDeposition.Cell.Slab

/-
Le Chen. Proof of SiteSlab, the numbers: the number of slabs, the gain δ = c₀ b³ against a
power of h, and the count of the tests over the starts and the radii. Book, Chapter 15. The
proof of `site_count` follows `Slab.slab_count`, with the power P free.
-/
module

public import TetrominoDeposition.Cell.SlabWinnerClosure

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Cell

namespace SiteSlab

lemma power_low {c b h ρ D : ℝ} (hc : 0 < c) (hh : 1 ≤ h) (hD : 0 < D) (hρ : ρ * (3 * D) ≤ 1/2)
    (hb : h^(-ρ) ≤ b) : c^D * h^(-(1/2) : ℝ) ≤ (c * b^3)^D := by
  have h0 : 0 < h := by linarith
  have p := Real.rpow_pos_of_pos h0 (-ρ)
  have b0 : 0 < b := p.trans_le hb
  rw [Real.mul_rpow hc.le (by positivity)]
  have e : ((h^(-ρ))^3)^D = h^(-(ρ*(3*D))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_mul h0.le]
    congr 1; push_cast; ring
  have g : h^(-(1/2) : ℝ) ≤ (b^3)^D := by
    calc h^(-(1/2) : ℝ) ≤ h^(-(ρ*(3*D))) :=
          Real.rpow_le_rpow_of_exponent_le hh (by linarith)
      _ = ((h^(-ρ))^3)^D := e.symm
      _ ≤ (b^3)^D := by gcongr
  gcongr

theorem site_count {om P m Cp L : ℝ} (hom : 0 < om) (hP : 2 ≤ P)
    (hPo : 1 ≤ P * om) (hm : 0 < m) (hCp : 1 ≤ Cp) (hL : 1 ≤ L) :
    ∃ H : ℝ, 10 ≤ H ∧ ∀ (h b d : ℝ) (ℓ : ℕ), H ≤ h → 0 < b → b ≤ 1/2 → h^(-(1/4) : ℝ) ≤ b →
      1 ≤ ℓ → L * h ≤ b * ℓ → b * ℓ ≤ 2 * L * h → m * h^(-(1/2) : ℝ) ≤ d →
      ∃ k : ℕ, 1 ≤ k ∧ h^P ≤ k * ℓ ∧ (k:ℝ) * ℓ ≤ 2 * h^P ∧ h ≤ h^P ∧ 5 * h^P ≤ h^(P+1) ∧
        Cp * h ≤ d * (k * ℓ) ∧ Cp * Real.log (2 + k * ℓ) ≤ d * ℓ ∧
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
  refine ⟨k,Nat.ceil_pos.2 (by positivity),k₁,k₂,hhP,by linarith,?_,?_,fun Y hY => ?_⟩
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

/-- The tests over the starts within A of i and the radii 2^e r, at one dyadic size. -/
lemma start_count {i : ℤ} {A r C K : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C) (hA : A ≤ C * r)
    (hK : 2*C + 2 ≤ K) (j : ℕ) :
    {p : {a : ℤ // |(a:ℝ) - i| ≤ A} × ℕ |
        (2:ℝ)^p.2 * r ≤ 2^j ∧ (2:ℝ)^j ≤ 2 * ((2:ℝ)^p.2 * r)}.encard ≤
      ((⌈K * (1 + (2:ℝ)^j)^K⌉₊ : ℕ) : ℕ∞) := by
  let S := {p : {a : ℤ // |(a:ℝ) - i| ≤ A} × ℕ |
        (2:ℝ)^p.2 * r ≤ 2^j ∧ (2:ℝ)^j ≤ 2 * ((2:ℝ)^p.2 * r)}
  change S.encard ≤ _
  let n := ⌊C * (2:ℝ)^j⌋₊
  let φ : {a : ℤ // |(a:ℝ) - i| ≤ A} × ℕ → ℤ × ℕ := fun p => (p.1.1,p.2)
  have hφ : Injective φ := by
    rintro ⟨⟨a,ha⟩,e⟩ ⟨⟨a',ha'⟩,e'⟩ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  have sub : φ '' S ⊆ ((Finset.Icc (i - n) (i + n) ×ˢ Finset.range (j+1) : Finset (ℤ × ℕ)) :
      Set (ℤ × ℕ)) := by
    rintro _ ⟨⟨⟨a,ha⟩,e⟩,⟨he,-⟩,rfl⟩
    dsimp only at he
    have p1 : (1:ℝ) ≤ 2^e := one_le_pow₀ one_le_two
    have h₁ : (2:ℝ)^e ≤ 2^j := (le_mul_of_one_le_right (by positivity) hr).trans he
    have h₂ : e ≤ j := (pow_le_pow_iff_right₀ (one_lt_two : (1:ℝ) < 2)).1 h₁
    have h₃ : r ≤ 2^j := (le_mul_of_one_le_left (by linarith) p1).trans he
    have h₄ : ((a - i).natAbs : ℝ) ≤ C * 2^j := by
      rw [Nat.cast_natAbs]; push_cast
      exact ha.trans (hA.trans (by gcongr))
    have h₅ : (a - i).natAbs ≤ n := Nat.le_floor h₄
    refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_Icc.2 ?_,Finset.mem_range.2 ?_⟩)
    · dsimp only [φ]; omega
    · dsimp only [φ]; omega
  rw [← hφ.encard_image S]
  refine (encard_le_encard sub).trans ?_
  rw [encard_coe_eq_coe_finsetCard, Finset.card_product, Int.card_Icc, Finset.card_range]
  have e : (i + n + 1 - (i - n)).toNat = 2*n+1 := by omega
  rw [e]
  have h₁ : ((j+1 : ℕ) : ℝ) ≤ 1 + 2^j := by
    have : ((j:ℕ):ℝ) ≤ 2^j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
    push_cast; linarith
  have h₂ : ((2*n+1 : ℕ) : ℝ) ≤ K * (1 + 2^j) := by
    have g : (n:ℝ) ≤ C * 2^j := Nat.floor_le (by positivity)
    have g' : (2*C+2) * (1 + (2:ℝ)^j) ≤ K * (1 + 2^j) := by gcongr
    have g₃ : (0:ℝ) < 2^j := by positivity
    push_cast; linarith
  have b1 : (1:ℝ) ≤ 1 + 2^j := by linarith [show (0:ℝ) < 2^j by positivity]
  have h₃ : (1 + (2:ℝ)^j) * (1 + 2^j) ≤ (1 + (2:ℝ)^j)^K := by
    have := Real.rpow_le_rpow_of_exponent_le b1 (show (2:ℝ) ≤ K by linarith)
    rwa [Real.rpow_two, sq] at this
  have h₄ : (((2*n+1)*(j+1) : ℕ) : ℝ) ≤ K * (1 + (2:ℝ)^j)^K := by
    rw [Nat.cast_mul]
    calc ((2*n+1 : ℕ):ℝ) * ((j+1 : ℕ):ℝ) ≤ K * (1 + 2^j) * (1 + 2^j) :=
          mul_le_mul h₂ h₁ (Nat.cast_nonneg _) (mul_nonneg (by linarith) (by positivity))
      _ = K * ((1 + 2^j) * (1 + 2^j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by linarith)
  have : (2*n+1)*(j+1) ≤ ⌈K * (1 + (2:ℝ)^j)^K⌉₊ := by
    exact_mod_cast h₄.trans (Nat.le_ceil _)
  exact_mod_cast this

end SiteSlab

end TetrominoDeposition.Cell

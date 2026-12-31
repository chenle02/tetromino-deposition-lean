/-
Le Chen. The window of the gradients: a power of ℓ = log(2+n) on which the winners move
much less than a connection reaches. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.CutsScales

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Exchange.Weights

open Shells.Variables (Scales)

variable {S : Scales} {v : ℝ → ℝ}

/-- The upper growth of the widths from the first physical scale. -/
lemma width_upper (h : S.Physical v) {t : ℝ} (ht : S.t₀ ≤ t) :
    S.W t ≤ S.R^2*S.W S.t₀*t^(2*S.b) := by
  have h0 : 0 < S.t₀ := one_pos.trans_le h.t₀_ge
  have ht0 : 0 < t := h0.trans_le ht
  have hb : 0 < S.b := h.a_pos.trans h.ab
  have hR : 0 < S.R := one_pos.trans_le h.R_ge
  have h1 := (h.ratios _ t le_rfl ht).2.1
  rw [div_le_iff₀ (h.pos _ h0)] at h1
  have h2 : (t/S.t₀)^S.b ≤ t^S.b :=
    Real.rpow_le_rpow (by positivity) (div_le_self ht0.le h.t₀_ge) hb.le
  have hB := h.pos _ h0
  have h3 : S.B t ≤ S.R*t^S.b*S.B S.t₀ := h1.trans (by gcongr)
  have h4 := pow_le_pow_left₀ (h.pos t ht0).le h3 2
  have e : t^(2*S.b) = (t^S.b)^2 := by
    rw [← Real.rpow_mul_natCast ht0.le]; congr 1; push_cast; ring
  rw [e]
  calc S.W t = S.B t^2 := rfl
    _ ≤ _ := h4
    _ = _ := by simp only [Scales.W,Shells.Variables.width]; ring

lemma width_mono (h : S.Physical v) {t : ℝ} (ht : S.t₀ ≤ t) : S.W S.t₀ ≤ S.W t := by
  have h0 : 0 < S.t₀ := one_pos.trans_le h.t₀_ge
  exact pow_le_pow_left₀ (h.pos _ h0).le (h.mono h0 (h0.trans_le ht) ht) 2

/-- The window ⌈ℓ^A⌉ and the conditions on it. -/
lemma tuned (h : S.Physical v) {d C K : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (hK : 0 ≤ K) (k m : ℕ) :
    ∃ A : ℕ, ∃ X : ℝ, 1 ≤ X ∧ ∀ y : ℝ, X ≤ y → ∃ w : ℕ, 1 ≤ w ∧ S.t₀ ≤ w ∧ y^2 ≤ w ∧
      C*(K*y^2)^m ≤ w ∧ C*(K*y^2)^k*S.W w + y^2 + 3 + d ≤ d*w ∧ 200*(w:ℝ) ≤ y^(A+1) := by
  have h0 : 0 < S.t₀ := one_pos.trans_le h.t₀_ge
  have hc : 0 < 1-2*S.b := by linarith [h.b_lt]
  have hW : 0 < S.R^2*S.W S.t₀ :=
    mul_pos (pow_pos (one_pos.trans_le h.R_ge) 2) (pow_pos (h.pos _ h0) 2)
  obtain ⟨A₀,hA₀⟩ := exists_nat_ge ((2*k+1:ℝ)/(1-2*S.b))
  let A := A₀ + 2*m + 3
  have hA : (2*k+1:ℝ) ≤ A*(1-2*S.b) := by
    rw [div_le_iff₀ hc] at hA₀
    refine hA₀.trans (mul_le_mul_of_nonneg_right ?_ hc.le)
    simp only [A]; push_cast
    have := Nat.cast_nonneg (α := ℝ) m
    linarith
  let X := 400 + S.t₀ + C*K^m + 2*(C*K^k*(S.R^2*S.W S.t₀))/d + 2*(4+d)/d
  have p1 : 0 ≤ C*K^m := by positivity
  have p2 : 0 ≤ 2*(C*K^k*(S.R^2*S.W S.t₀))/d := by positivity
  have p3 : 0 ≤ 2*(4+d)/d := by positivity
  refine ⟨A,X,by simp only [X]; linarith,fun y hy => ⟨⌈y^A⌉₊,?_⟩⟩
  simp only [X] at hy
  have y1 : 1 ≤ y := by linarith
  have y0 : 0 < y := by linarith
  have up {i j : ℕ} (hij : i ≤ j) : y^i ≤ y^j := pow_le_pow_right₀ y1 hij
  set w := ⌈y^A⌉₊ with hw
  have hw1 : y^A ≤ w := Nat.le_ceil _
  have hw2 : (w:ℝ) ≤ y^A+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hyA : 1 ≤ y^A := one_le_pow₀ y1
  have hw0 : (1:ℝ) ≤ w := hyA.trans hw1
  have hy' : y ≤ w := by
    have := up (show 1 ≤ A by omega)
    rw [pow_one] at this
    exact this.trans hw1
  have ht : S.t₀ ≤ w := by linarith
  refine ⟨by exact_mod_cast hw0,ht,(up (show 2 ≤ A by omega)).trans hw1,?_,?_,?_⟩
  · calc C*(K*y^2)^m = (C*K^m)*y^(2*m) := by rw [mul_pow,← pow_mul]; ring
      _ ≤ y*y^(2*m) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = y^(2*m+1) := by ring
      _ ≤ _ := (up (show 2*m+1 ≤ A by omega)).trans hw1
  · have r1 : y^2+3+d ≤ d/2*w := by
      have q1 : 2*(4+d) ≤ y*d := by rw [← div_le_iff₀ hd]; linarith
      have q2 : 1 ≤ y^2 := one_le_pow₀ y1
      have q3 := up (show 3 ≤ A by omega)
      calc y^2+3+d ≤ (4+d)*y^2 := by nlinarith
        _ ≤ (y*d/2)*y^2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = d/2*y^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (q3.trans hw1) (by positivity)
    have hwp : (0:ℝ) < w := by linarith
    have r2 : y^(2*k+1) ≤ (w:ℝ)^(1-2*S.b) := by
      calc y^(2*k+1) = y^((2*k+1:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ y^((A:ℝ)*(1-2*S.b)) :=
            Real.rpow_le_rpow_of_exponent_le y1 (by push_cast; exact hA)
        _ = (y^A)^(1-2*S.b) := by rw [Real.rpow_mul y0.le,Real.rpow_natCast]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hw1 hc.le
    have r3 : C*(K*y^2)^k*S.W w ≤ d/2*w := by
      have q1 : 2*(C*K^k*(S.R^2*S.W S.t₀)) ≤ y*d := by rw [← div_le_iff₀ hd]; linarith
      have e : (w:ℝ)^(1-2*S.b)*(w:ℝ)^(2*S.b) = w := by rw [← Real.rpow_add hwp]; simp
      calc C*(K*y^2)^k*S.W w ≤ C*(K*y^2)^k*(S.R^2*S.W S.t₀*(w:ℝ)^(2*S.b)) :=
            mul_le_mul_of_nonneg_left (width_upper h ht) (by positivity)
        _ = (C*K^k*(S.R^2*S.W S.t₀))*y^(2*k)*(w:ℝ)^(2*S.b) := by
            rw [mul_pow,← pow_mul]; ring
        _ ≤ (y*d/2)*y^(2*k)*(w:ℝ)^(2*S.b) := by gcongr; linarith
        _ = d/2*y^(2*k+1)*(w:ℝ)^(2*S.b) := by ring
        _ ≤ d/2*(w:ℝ)^(1-2*S.b)*(w:ℝ)^(2*S.b) := by gcongr
        _ = d/2*w := by rw [mul_assoc,e]
    linarith
  · calc 200*(w:ℝ) ≤ 400*y^A := by linarith
      _ ≤ y*y^A := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

/-- The logarithm in the size. -/
def ell (n : ℕ) : ℝ := Real.log (2+(n:ℝ))

lemma ell_ge {n : ℕ} (hn : 1 ≤ n) : 1 ≤ ell n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [ell,Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma ell_tendsto : Tendsto ell atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)

/-- The logarithmic parameter of the ordinary intervals. -/
lemma param_le {n : ℕ} (hn : 1 ≤ n) {W T w : ℝ} (hW : 0 < W) (hw : 1 ≤ w) (hT0 : 0 ≤ T)
    (hT : T ≤ (n:ℝ)^2) :
    ell n^2 + Real.log (2+T/w) + Real.log (2+(1+(n:ℝ)^2/W)+1) ≤
      (5+Real.log (4+1/W))*ell n^2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 := ell_ge hn
  have hK : 0 ≤ Real.log (4+1/W) := Real.log_nonneg (by have : 0 < 1/W := by positivity
                                                        linarith)
  have e2 : Real.log ((2+(n:ℝ))^2) = 2*ell n := by rw [Real.log_pow]; norm_num [ell]
  have a1 : Real.log (2+T/w) ≤ 2*ell n := by
    rw [← e2]
    have h2 : T/w ≤ T := div_le_self hT0 hw
    have h3 : 0 ≤ T/w := by positivity
    exact Real.log_le_log (by linarith) (by nlinarith)
  have a2 : Real.log (2+(1+(n:ℝ)^2/W)+1) ≤ Real.log (4+1/W) + 2*ell n := by
    rw [← e2,← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have h3 : (n:ℝ)^2 ≤ (2+(n:ℝ))^2 := by nlinarith
    have h4 : (1:ℝ) ≤ (2+(n:ℝ))^2 := by nlinarith
    have h5 : (n:ℝ)^2/W ≤ 1/W*(2+(n:ℝ))^2 := by
      rw [div_eq_mul_one_div,mul_comm]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    calc 2+(1+(n:ℝ)^2/W)+1 ≤ 4*(2+(n:ℝ))^2+1/W*(2+(n:ℝ))^2 := by linarith
      _ = _ := by ring
  have h6 : ell n ≤ ell n^2 := by nlinarith
  have h7 : 1 ≤ ell n^2 := one_le_pow₀ h1
  nlinarith [mul_le_mul_of_nonneg_left h7 hK]

/-- The rare events lose every power, also after a union over n^6 choices. -/
lemma rare_power {J : ℝ} (hJ : 0 ≤ J) : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^(6:ℕ)*Real.exp (-ell n^2) ≤ (n:ℝ)^(-J) := by
  filter_upwards [ell_tendsto.eventually_ge_atTop (J+6),eventually_ge_atTop 1] with n h1 h2
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h2
  have hn0 : (0:ℝ) < n := by linarith
  have h3 : Real.log n ≤ ell n := Real.log_le_log hn0 (by linarith)
  have h4 : 0 ≤ Real.log n := Real.log_nonneg hn
  rw [Real.rpow_def_of_pos hn0,show (n:ℝ)^(6:ℕ) = Real.exp (Real.log n*6) by
    rw [← Real.rpow_def_of_pos hn0]; norm_cast,← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul h3 h1 (by linarith) (h4.trans h3)]

/-- Every power of the logarithm is below n. -/
lemma ell_power (A : ℕ) (c : ℝ) : ∀ᶠ n : ℕ in atTop, c*ell n^A ≤ n := by
  have hx : Tendsto (fun n : ℕ => 2+(n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have ho := (Real.isLittleO_pow_log_id_atTop (n := A)).bound
    (show 0 < (3*(|c|+1))⁻¹ by positivity)
  filter_upwards [hx.eventually ho,eventually_ge_atTop 1] with n h1 h2
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h2
  have hl : 0 ≤ ell n := zero_le_one.trans (ell_ge h2)
  have h3 : ell n^A ≤ (3*(|c|+1))⁻¹*(2+(n:ℝ)) := by
    have h1' : ‖ell n^A‖ ≤ (3*(|c|+1))⁻¹*‖(2+(n:ℝ))‖ := h1
    rwa [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at h1'
  calc c*ell n^A ≤ (|c|+1)*ell n^A :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) (by positivity)
    _ ≤ (|c|+1)*((3*(|c|+1))⁻¹*(2+(n:ℝ))) := by gcongr
    _ = (2+(n:ℝ))/3 := by field_simp
    _ ≤ n := by linarith

end TetrominoDeposition.Exchange.Weights

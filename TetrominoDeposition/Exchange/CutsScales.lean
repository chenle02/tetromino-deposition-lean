/-
Le Chen. The scales of the early exclusion. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Scales

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Asymptotics

namespace TetrominoDeposition.Exchange.Early

open Shells.Variables (Scales)

variable {S : Scales} {v : ℝ → ℝ} {ζ g η e : ℝ}

/-- The logarithm in the horizon n^(1+ζ). -/
def lg (ζ : ℝ) (n : ℕ) : ℝ := Real.log (2+(n:ℝ)^(1+ζ))

lemma lg_power (hζ : 0 < ζ) (hζ' : ζ < 1/2) (A b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, A * lg ζ n^b ≤ (n:ℝ)^c := by
  have hx : Tendsto (fun n : ℕ => 2+(n:ℝ)^(1+ζ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
  have hA : 0 < |A|+1 := by positivity
  have ho := (isLittleO_log_rpow_rpow_atTop b (show 0 < c/3 by linarith)).bound
    (show 0 < (|A|+1)⁻¹ by positivity)
  filter_upwards [hx.eventually ho,eventually_ge_atTop 2] with n h1 h2
  have hn : (2:ℝ) ≤ n := by exact_mod_cast h2
  have hT : 0 ≤ (n:ℝ)^(1+ζ) := by positivity
  have hl : 0 ≤ lg ζ n := Real.log_nonneg (by linarith)
  have h3 : lg ζ n^b ≤ (|A|+1)⁻¹*(2+(n:ℝ)^(1+ζ))^(c/3) := by
    change ‖lg ζ n^b‖ ≤ _ at h1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hl b),Real.norm_of_nonneg (by positivity)] at h1
    exact h1
  have h4 : (n:ℝ)^(1+ζ) ≤ (n:ℝ)^(2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h5 : 2+(n:ℝ)^(1+ζ) ≤ (n:ℝ)^(3:ℝ) := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h4
    nlinarith [mul_le_mul hn hn (by norm_num) (by linarith)]
  calc A*lg ζ n^b ≤ (|A|+1)*lg ζ n^b :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) (Real.rpow_nonneg hl _)
    _ ≤ (|A|+1)*((|A|+1)⁻¹*(2+(n:ℝ)^(1+ζ))^(c/3)) := by gcongr
    _ = (2+(n:ℝ)^(1+ζ))^(c/3) := by field_simp
    _ ≤ ((n:ℝ)^(3:ℝ))^(c/3) := Real.rpow_le_rpow (by positivity) h5 (by positivity)
    _ = (n:ℝ)^c := by rw [← Real.rpow_mul (by positivity)]; congr 1; ring

/-- Lower and upper growth of the widths between two physical scales. -/
lemma width_ratio (h : S.Physical v) {s t : ℝ} (hs : S.t₀ ≤ s) (ht : s ≤ t) :
    (t/s)^(2*S.a) * S.W s ≤ S.R^2 * S.W t := by
  have hs0 : 0 < s := one_pos.trans_le (h.t₀_ge.trans hs)
  have ht0 : 0 < t := hs0.trans_le ht
  have hR : 0 < S.R := one_pos.trans_le h.R_ge
  have h1 := (h.ratios s t hs ht).1
  rw [div_le_div_iff₀ hR (h.pos s hs0)] at h1
  have h2 := pow_le_pow_left₀ (mul_nonneg (by positivity) (h.pos s hs0).le) h1 2
  have e : (t/s)^(2*S.a) = ((t/s)^S.a)^2 := by
    rw [← Real.rpow_mul_natCast (by positivity)]; congr 1; push_cast; ring
  rw [e]
  calc ((t/s)^S.a)^2*S.W s = ((t/s)^S.a*S.B s)^2 := by
        simp only [Scales.W,Shells.Variables.width]; ring
    _ ≤ (S.B t*S.R)^2 := h2
    _ = _ := by simp only [Scales.W,Shells.Variables.width]; ring

/-- A factor two costs a constant, and the power of the early time is gained twice. -/
lemma width_early (h : S.Physical v) {x e : ℝ} (hx : S.t₀ ≤ x) (hs : S.t₀ ≤ 2*x^(1-e))
    (he : 0 < e) : x^(2*(S.a*e))*S.W (2*x^(1-e)) ≤ 2*4^S.a*S.R^2*S.W x := by
  have hx1 : 1 ≤ x := h.t₀_ge.trans hx
  have hx0 : 0 < x := by linarith
  set s := 2*x^(1-e) with hsd
  have hs0 : 0 < s := by positivity
  have hW : 0 < S.W x := pow_pos (h.pos _ hx0) 2
  have hR2 : 1 ≤ S.R^2 := one_le_pow₀ h.R_ge
  have h4a : 0 < (4:ℝ)^S.a := by positivity
  have hxe : x = x^e*x^(1-e) := by rw [← Real.rpow_add hx0]; simp
  have hp : 0 < x^(1-e) := by positivity
  have h2a : ((2:ℝ))^(2*S.a) = 4^S.a := by
    rw [Real.rpow_mul (by norm_num)]; norm_num
  rcases le_total s x with hc | hc
  · have h1 := width_ratio h hs hc
    have e1 : (x/s)^(2*S.a) = x^(2*(S.a*e))/4^S.a := by
      have : x/s = x^e/2 := by
        rw [hsd,div_eq_div_iff (by positivity) two_ne_zero]
        calc x*2 = (x^e*x^(1-e))*2 := by rw [← hxe]
          _ = _ := by ring
      rw [this,Real.div_rpow (by positivity) (by norm_num),← Real.rpow_mul hx0.le,h2a]
      congr 2; ring
    rw [e1,div_mul_eq_mul_div,div_le_iff₀ h4a] at h1
    have h2 : 0 ≤ S.R^2*S.W x*4^S.a := by positivity
    calc _ ≤ S.R^2*S.W x*4^S.a := h1
      _ ≤ _ := by linarith
  · have hu := (h.ratios x s hx hc).2.2
    rw [div_le_iff₀ (h.pos _ hx0)] at hu
    have hsx : s ≤ 2*x := by
      have : x^(1-e) ≤ x := by
        conv_rhs => rw [← Real.rpow_one x]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      linarith
    have h3 : S.W s ≤ 2*S.W x := by
      have h4 := pow_le_pow_left₀ (h.pos _ hs0).le hu 2
      rw [mul_pow,Real.sq_sqrt (by positivity)] at h4
      exact h4.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hx0).mpr hsx) hW.le)
    have h4 : x^e ≤ 2 := by
      have : x^e*x^(1-e) ≤ 2*x^(1-e) := by rw [← hxe]; exact hc
      exact le_of_mul_le_mul_right this hp
    have h5 : x^(2*(S.a*e)) ≤ 4^S.a := by
      rw [show 2*(S.a*e) = e*(2*S.a) by ring,Real.rpow_mul hx0.le,← h2a]
      exact Real.rpow_le_rpow (by positivity) h4 (by linarith [h.a_pos])
    have hWs : 0 ≤ S.W s := (pow_pos (h.pos _ hs0) 2).le
    calc _ ≤ 4^S.a*(2*S.W x) := mul_le_mul h5 h3 hWs h4a.le
      _ = 2*4^S.a*1*S.W x := by ring
      _ ≤ _ := by gcongr

/-- The gap of the lists exceeds twice the range and the slack. -/
lemma gap_early {x g a ae C A L l u K K₂ w W : ℝ} (hx : 1 ≤ x) (hg : g ≤ ae) (ha : g ≤ a)
    (hC : 0 ≤ C) (hw : 0 ≤ w) (hW : 0 < W) (hK : 0 < K) (hK₂ : 0 < K₂) (hL : L ≤ A*l)
    (h1 : x^(2*ae)*w ≤ K*W) (h2 : 32*C*A*K*l ≤ x^ae)
    (h3 : 16*K₂*u ≤ x^a) (h4 : x^(2*a) ≤ K₂*W) :
    2*(C*L*w)+u < x^(-g)*W/4 := by
  have hx0 : 0 < x := by linarith
  have p1 : x^(-ae) ≤ x^(-g) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have p2 : x^(-a) ≤ x^(-g) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have e1 : x^(2*ae) = x^ae*x^ae := by rw [← Real.rpow_add hx0]; congr 1; ring
  have e2 : x^(2*a) = x^a*x^a := by rw [← Real.rpow_add hx0]; congr 1; ring
  have q1 : x^ae*x^(-ae) = 1 := by rw [← Real.rpow_add hx0]; simp
  have q2 : x^a*x^(-a) = 1 := by rw [← Real.rpow_add hx0]; simp
  have a0 : 0 < x^ae := by positivity
  have b0 : 0 < x^a := by positivity
  have c0 : 0 < x^(-g)*W := by positivity
  have r1 : 32*K*(C*L*w) ≤ x^ae*w := by
    calc 32*K*(C*L*w) ≤ 32*K*(C*(A*l)*w) := by gcongr
      _ = 32*C*A*K*l*w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hw
  have r2 : x^ae*w ≤ K*W*x^(-ae) := by
    calc x^ae*w = (x^(2*ae)*w)*x^(-ae) := by rw [e1]; linear_combination (-(x^ae*w))*q1
      _ ≤ _ := by gcongr
  have r3 : 32*(C*L*w) ≤ W*x^(-ae) := by
    refine le_of_mul_le_mul_left ?_ hK
    linarith
  have r4 : 16*u ≤ W*x^(-a) := by
    refine le_of_mul_le_mul_left ?_ hK₂
    calc K₂*(16*u) = 16*K₂*u := by ring
      _ ≤ x^a := h3
      _ = x^(2*a)*x^(-a) := by rw [e2]; linear_combination (-(x^a))*q2
      _ ≤ K₂*W*x^(-a) := by gcongr
      _ = _ := by ring
  have r5 : W*x^(-ae) ≤ x^(-g)*W := by rw [mul_comm]; gcongr
  have r6 : W*x^(-a) ≤ x^(-g)*W := by rw [mul_comm]; gcongr
  linarith

/-- The logarithmic parameter of the ordinary intervals at the chosen scales. -/
def level (ζ e : ℝ) (n : ℕ) : ℝ :=
  lg ζ n^2 + Real.log (2+(n:ℝ)^(1+ζ)/(2*(n:ℝ)^(1-e))) + Real.log (2+(1+(n:ℝ)^(1+ζ))+1)

lemma level_power {n : ℕ} {e : ℝ} (hn1 : (1:ℝ) ≤ n) (he' : e ≤ 1/2) (hone : 1 ≤ lg ζ n) (j : ℕ) :
    0 ≤ level ζ e n ∧ level ζ e n^j ≤ 4^j*lg ζ n^(2*(j:ℝ)) := by
  have hT0 : 0 < (n:ℝ)^(1+ζ) := by positivity
  have hs1 : 1 ≤ (n:ℝ)^(1-e) := Real.one_le_rpow hn1 (by linarith)
  have hs0 : 0 < 2*(n:ℝ)^(1-e) := by positivity
  have hd : 0 ≤ (n:ℝ)^(1+ζ)/(2*(n:ℝ)^(1-e)) := by positivity
  have hd' : (n:ℝ)^(1+ζ)/(2*(n:ℝ)^(1-e)) ≤ (n:ℝ)^(1+ζ) := div_le_self hT0.le (by linarith)
  have a0 : 0 ≤ Real.log (2+(n:ℝ)^(1+ζ)/(2*(n:ℝ)^(1-e))) := Real.log_nonneg (by linarith)
  have b0 : 0 ≤ Real.log (2+(1+(n:ℝ)^(1+ζ))+1) := Real.log_nonneg (by linarith)
  have a1 : Real.log (2+(n:ℝ)^(1+ζ)/(2*(n:ℝ)^(1-e))) ≤ lg ζ n :=
    Real.log_le_log (by linarith) (by linarith)
  have b1 : Real.log (2+(1+(n:ℝ)^(1+ζ))+1) ≤ 2*lg ζ n := by
    have e1 : 2*lg ζ n = Real.log ((2+(n:ℝ)^(1+ζ))^2) := by rw [Real.log_pow]; push_cast; rfl
    rw [e1]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have h0 : 0 ≤ level ζ e n := by
    unfold level; linarith [sq_nonneg (lg ζ n)]
  have h4 : level ζ e n ≤ 4*lg ζ n^2 := by
    unfold level; nlinarith
  refine ⟨h0,(pow_le_pow_left₀ h0 h4 j).trans_eq ?_⟩
  rw [mul_pow,← pow_mul,show 2*(j:ℝ) = ((2*j:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]

structure Ready (S : Scales) (ζ g e C D J : ℝ) (k m n : ℕ) : Prop where
  start : S.t₀ ≤ 2*(n:ℝ)^(1-e)
  fits : 2*(n:ℝ)^(1-e) ≤ (n:ℝ)^(1+ζ)
  one : 1 ≤ lg ζ n
  long : C*level ζ e n^m ≤ 2*(n:ℝ)^(1-e)
  width : 1 ≤ S.W ((n:ℝ)^(1+ζ))
  slack : lg ζ n^D ≤ S.B (2*(n:ℝ)^(1-e))
  early : 2*(C*level ζ e n^k*S.W (2*(n:ℝ)^(1-e))) + lg ζ n^D < (n:ℝ)^(-g)*S.W n/4
  rare : Real.exp (-(lg ζ n^2)) ≤ (n:ℝ)^(-J)

theorem ready (h : S.Physical v) (hζ : 0 < ζ) (hζ' : ζ < 1/2) (hη : 0 < η) (ha : η ≤ S.a)
    (he : 0 < e) (he' : e ≤ 1/2) (hg : g ≤ η*e/2) {C : ℝ} (hC : 1 ≤ C) (D J : ℝ) (hJ : 0 < J)
    (k m : ℕ) : ∀ᶠ n : ℕ in atTop, Ready S ζ g e C D J k m n := by
  have ht0 : 0 < S.t₀ := one_pos.trans_le h.t₀_ge
  have hR : 0 < S.R := one_pos.trans_le h.R_ge
  have hWt : 0 < S.W S.t₀ := pow_pos (h.pos _ ht0) 2
  have big (c : ℝ) (hc : 0 < c) (A : ℝ) : ∀ᶠ n : ℕ in atTop, A ≤ (n:ℝ)^c :=
    ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop A
  have hae : 0 < S.a*e := mul_pos h.a_pos he
  have hle : η*e ≤ S.a*e := mul_le_mul_of_nonneg_right ha he.le
  have hae2 : S.a*e ≤ S.a/2 := by nlinarith [h.a_pos]
  filter_upwards [big (1-e) (by linarith) S.t₀,big (ζ+e) (by linarith) 2,big 1 one_pos S.t₀,
    big 1 one_pos 2,
    lg_power hζ hζ' (C*4^m) (2*m) (show 0 < 1-e by linarith),
    lg_power hζ hζ' (S.R*S.t₀^S.a/S.B S.t₀) D (show 0 < (1-e)*S.a by nlinarith [h.a_pos]),
    lg_power hζ hζ' (16*(S.R^2*S.t₀^(2*S.a)/S.W S.t₀)) D (show 0 < S.a by exact h.a_pos),
    lg_power hζ hζ' (32*C*4^k*(2*4^S.a*S.R^2)) (2*k) (show 0 < S.a*e by exact hae),
    big (2*S.a) (by linarith [h.a_pos]) (S.R^2*S.t₀^(2*S.a)/S.W S.t₀),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp J)]
    with n f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  rw [Real.rpow_one] at f3 f4
  have hn0 : (0:ℝ) < n := by linarith
  have hn1 : (1:ℝ) ≤ n := by linarith
  set T := (n:ℝ)^(1+ζ) with hT
  set s := 2*(n:ℝ)^(1-e) with hs
  have hT0 : 0 < T := by positivity
  have hs1 : 1 ≤ (n:ℝ)^(1-e) := Real.one_le_rpow hn1 (by linarith)
  have hs0 : 0 < s := by positivity
  have start : S.t₀ ≤ s := by linarith
  have hsn : s ≤ T := by
    have : T = (n:ℝ)^(ζ+e)*(n:ℝ)^(1-e) := by rw [hT,← Real.rpow_add hn0]; congr 1; ring
    rw [this]; exact mul_le_mul_of_nonneg_right f2 (by positivity)
  have hnT : (n:ℝ) ≤ T := by
    conv_lhs => rw [← Real.rpow_one (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hlog : Real.log n ≤ lg ζ n := Real.log_le_log hn0 (by change (n:ℝ) ≤ 2+T; linarith)
  have hone : 1 ≤ lg ζ n := by
    rw [lg,Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hpow := fun j => (level_power hn1 he' hone j).2
  have hWn : 0 < S.W n := pow_pos (h.pos _ hn0) 2
  have hWs : 0 < S.W s := pow_pos (h.pos _ hs0) 2
  -- the width at n from below
  have low : (n:ℝ)^(2*S.a) ≤ S.R^2*S.t₀^(2*S.a)/S.W S.t₀*S.W n := by
    have := width_ratio h le_rfl f3
    rw [Real.div_rpow hn0.le ht0.le,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at this
    rw [div_mul_eq_mul_div,le_div_iff₀ hWt]
    nlinarith
  refine ⟨start,hsn,hone,?_,?_,?_,?_,?_⟩
  · calc C*level ζ e n^m ≤ C*(4^m*lg ζ n^(2*(m:ℝ))) := by gcongr; exact hpow m
      _ = C*4^m*lg ζ n^(2*(m:ℝ)) := by ring
      _ ≤ (n:ℝ)^(1-e) := f5
      _ ≤ s := by linarith
  · have h1 : S.W n ≤ S.W T :=
      pow_le_pow_left₀ (h.pos _ hn0).le (h.mono hn0 hT0 hnT) 2
    refine le_trans ?_ h1
    have hK : 0 < S.R^2*S.t₀^(2*S.a)/S.W S.t₀ := by positivity
    exact (le_mul_iff_one_le_right hK).mp (f9.trans low)
  · have h1 := (h.ratios S.t₀ s le_rfl start).1
    rw [div_le_div_iff₀ hR (h.pos _ ht0),Real.div_rpow hs0.le ht0.le,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)] at h1
    have h2 : (n:ℝ)^((1-e)*S.a) ≤ s^S.a := by
      rw [Real.rpow_mul hn0.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) h.a_pos.le
    have hB := h.pos _ ht0
    have h3 : S.R*S.t₀^S.a/S.B S.t₀*lg ζ n^D ≤ s^S.a := f6.trans h2
    rw [div_mul_eq_mul_div,div_le_iff₀ hB] at h3
    have h4 : S.R*S.t₀^S.a*lg ζ n^D ≤ S.R*S.t₀^S.a*S.B s := by nlinarith
    exact le_of_mul_le_mul_left h4 (by positivity)
  · have hK : 0 < 2*4^S.a*S.R^2 := by positivity
    have hK₂ : 0 < S.R^2*S.t₀^(2*S.a)/S.W S.t₀ := by positivity
    have hC0 : 0 ≤ C := by linarith
    have g1 : g ≤ S.a*e := by linarith
    have g2 : g ≤ S.a := by linarith
    have hw := width_early h f3 start he
    exact gap_early (x := n) (g := g) (a := S.a) (ae := S.a*e) (C := C) (A := 4^k)
      (L := level ζ e n^k) (l := lg ζ n^(2*(k:ℝ))) (u := lg ζ n^D) (K := 2*4^S.a*S.R^2)
      (K₂ := S.R^2*S.t₀^(2*S.a)/S.W S.t₀) (w := S.W s) (W := S.W n)
      hn1 g1 g2 hC0 hWs.le hWn hK hK₂ (hpow k) hw f8 f7 low
  · have h1 : J ≤ lg ζ n := by
      rw [← Real.log_exp J]
      exact (Real.log_le_log (Real.exp_pos _) f10).trans hlog
    rw [Real.rpow_def_of_pos hn0]
    refine Real.exp_le_exp.mpr ?_
    have hl : 0 ≤ Real.log n := Real.log_nonneg hn1
    nlinarith

end TetrominoDeposition.Exchange.Early

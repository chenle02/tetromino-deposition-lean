/-
Le Chen. The return with a gain in one slab, with the choice of lengths and the probability of
the exceptional fields. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SlabFresh
public import TetrominoDeposition.Cell.SlabLengths
public import TetrominoDeposition.Cell.PowerReturnExclude
public import TetrominoDeposition.Cell.PowerReturnSpeed

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical SpatialTest Rate Return

universe u

namespace Slab

lemma length_power {K b D ℓ e : ℝ} (hK : 0 ≤ K) (hb : 0 < b) (hb1 : b ≤ 1)
    (h : K * b^(-D) ≤ ℓ) (he : e ≤ D) : K ≤ b^e * ℓ := by
  have h₁ : 1 ≤ b^(e-D) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by linarith)
  calc K ≤ K * b^(e-D) := le_mul_of_one_le_right hK h₁
    _ = b^e * (K * b^(-D)) := by rw [sub_eq_add_neg, Real.rpow_add hb]; ring
    _ ≤ b^e * ℓ := by gcongr

/-- The two parts of the exceptional set. -/
lemma bad_sum {X T Z C : ℝ} (hX : 10 ≤ X) (h₁ : Z ≤ X/4) (hT : 2*C ≤ T) (h₂ : Z ≤ T) :
    4 * Real.exp (-(1.75*X)) / Real.exp (-(1.2*X)) + C * Real.exp (-(2*T)) ≤ Real.exp (-Z) := by
  have e₁ : 4 * Real.exp (-(1.75*X)) / Real.exp (-(1.2*X)) =
      4 * Real.exp (-(0.3*X)) * Real.exp (-(X/4)) := by
    rw [mul_div_assoc, ← Real.exp_sub, mul_assoc, ← Real.exp_add]; congr 2; ring
  have e₂ : C * Real.exp (-(2*T)) = C * Real.exp (-T) * Real.exp (-T) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have g₁ : Real.exp (-(0.3*X)) ≤ 1/8 := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have := Real.quadratic_le_exp_of_nonneg (x := 0.3*X) (by linarith)
    nlinarith
  have g₂ : C * Real.exp (-T) ≤ 1/2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp T]
  have g₃ : Real.exp (-(X/4)) ≤ Real.exp (-Z) := Real.exp_le_exp.2 (by linarith)
  have g₄ : Real.exp (-T) ≤ Real.exp (-Z) := Real.exp_le_exp.2 (by linarith)
  rw [e₁, e₂]
  have p := Real.exp_pos (-(X/4))
  have p' := Real.exp_pos (-T)
  have q₁ := mul_le_mul_of_nonneg_right g₁ p.le
  have q₂ := mul_le_mul_of_nonneg_right g₂ p'.le
  linarith

/-- A power E at which b^E is below two given multiples of powers of b. -/
lemma small_power {c θ D : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hD : 0 < D) :
    ∃ E : ℝ, 0 < E ∧ ∀ b : ℝ, 0 < b → b ≤ 1/2 → b^E ≤ c * b^2 ∧ b^E ≤ θ * b^D := by
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (lt_min hc hθ) (show (1/2:ℝ) < 1 by norm_num)
  have hm₁ := hm.le.trans (min_le_left _ _)
  have hm₂ := hm.le.trans (min_le_right _ _)
  refine ⟨2 + D + m,by positivity,fun b hb hb2 => ?_⟩
  have b1 : b ≤ 1 := by linarith
  have e : b^(2 + D + m : ℝ) = b^2 * b^D * b^m := by
    rw [Real.rpow_add hb, Real.rpow_add hb, Real.rpow_natCast, Real.rpow_two]
  have h₁ : b^m ≤ (1/2:ℝ)^m := pow_le_pow_left₀ hb.le hb2 m
  have h₂ : b^D ≤ 1 := Real.rpow_le_one hb.le b1 hD.le
  have h₃ : b^2 ≤ 1 := pow_le_one₀ hb.le b1
  have p₂ : 0 < b^D := Real.rpow_pos_of_pos hb D
  have p₃ : 0 < b^2 := by positivity
  have p₁ : 0 < b^m := by positivity
  rw [e]
  constructor
  · calc b^2 * b^D * b^m ≤ b^2 * 1 * c := by gcongr; exact h₁.trans hm₁
      _ = c * b^2 := by ring
  · calc b^2 * b^D * b^m ≤ 1 * b^D * θ := by gcongr; exact h₁.trans hm₂
      _ = θ * b^D := by ring

lemma connected_mono {n : Counts} {M : Bits} {v : ℝ} {s₀ ℓ : Time} {i : ℤ} {W ε C C' : ℝ}
    (hC : C ≤ C') (h : ConnectedSlab n M v s₀ ℓ i W ε C) : ConnectedSlab n M v s₀ ℓ i W ε C' := by
  intro x y hx hy s t hs ht hst w h₁ h₂
  obtain ⟨q,V,hV,hV',hq⟩ := h x y hx hy s t hs ht hst w h₁ h₂
  exact ⟨q,V,hV,fun z hz => (hV' hz).trans (mul_le_mul_of_nonneg_right hC ℓ.coe_nonneg),hq⟩

lemma above_five (a b c d : ℝ) : ∃ K : ℝ, 10 ≤ K ∧ a ≤ K ∧ b ≤ K ∧ c ≤ K ∧ d ≤ K :=
  ⟨max 10 (max a (max b (max c d))),by simp⟩

end Slab

open Slab

theorem slabReturn : SlabReturnSupply.{u} := by
  intro α hα hconn I hI ⟨σ,cI,CI,hσ,hσ1,hcI,hCI,hB⟩ hdouble hret
  obtain ⟨D₄,C₄,c₄,hD₄,hC₄,hc₄,hconn⟩ := hconn
  obtain ⟨D₃,C₃,hD₃,hC₃,hret⟩ := hret
  let κ : ℝ := 1 / (10^5 * 289)
  have hκ : 0 < κ := by positivity
  let θ := c₄ * κ^D₄
  have hθ : 0 < θ := mul_pos hc₄ (Real.rpow_pos_of_pos hκ _)
  obtain ⟨E,hE,hEb⟩ := small_power (c := cI/4) (θ := θ/2) (by positivity) (by positivity) hD₄
  let A := 1.75 * CI + 1
  have hA : 1 ≤ A := by dsimp only [A]; linarith
  refine ⟨E,297*A + C₄,hE,by linarith,fun ρ hρ hρ1 => ?_⟩
  let D := D₃ + D₄ + 2
  obtain ⟨η,hη,hη1,hlen⟩ := lengths_exist hσ hσ1 hcI hCI hB hdouble (show 0 < D by positivity) hρ
  refine ⟨η,hη,hη1,fun L hL => ?_⟩
  obtain ⟨K,K₀,K₁,K₂,K₃,K₄⟩ := above_five C₃ (C₄ * κ^(-D₄)) (2*C₃/(c₄*κ^2)) (4*C₄/θ)
  obtain ⟨C',H,hC',hH,hlen⟩ := hlen L K hL (by linarith)
  refine ⟨C',H,hC',hH,fun h hh => ?_⟩
  obtain ⟨b,hb,hb2,hI2,hbK,hlen⟩ := hlen h hh
  have hb1 : b ≤ 1 := by linarith
  obtain ⟨w,l₀,hw,hl₀,hwb,hlb,hret⟩ := hret b hb hb2 hI2
  have hKD : C₃ * b^(-D₃) ≤ K * b^(-D) := by
    refine mul_le_mul K₁ (Real.rpow_le_rpow_of_exponent_ge hb hb1 ?_)
      (Real.rpow_nonneg hb.le _) (by linarith)
    dsimp only [D]; linarith
  obtain ⟨m,hm,hle⟩ := hlen w l₀ hw hl₀ (hwb.trans hKD) (hlb.trans hKD)
  refine ⟨b,w,m*l₀,hle,?_⟩
  obtain ⟨-,-,-,-,hwh,hℓ1,hLh,-,hX,-⟩ := hle
  have hret := hret m
  generalize m * l₀ = ℓ at hℓ1 hLh hX hret ⊢
  have hh1 : 1 ≤ h := hH.trans hh
  have ℓ1 : (1:ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  have hhℓ : 2*h ≤ ℓ := by nlinarith
  have hKℓ : K * b^(-D) ≤ ℓ :=
    hbK.trans ((Real.rpow_le_self_of_one_le hh1 (by norm_num)).trans (by linarith))
  have low : ∀ e ≤ D, K ≤ b^e * ℓ := fun e he => length_power (by linarith) hb hb1 hKℓ he
  have X10 : 10 ≤ ℓ * I b := by
    refine le_trans ?_ hX
    refine le_trans ?_ hbK
    refine K₀.trans (le_mul_of_one_le_right (by linarith) ?_)
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by dsimp only [D]; linarith)
  have hIb := hB b hb hb1
  have hIC : I b ≤ CI := hIb.2.trans
    (mul_le_of_le_one_right hCI.le (Real.rpow_le_one hb.le hb1 (by linarith)))
  have hret := hret (by
    refine le_trans ?_ hKℓ; exact hKD)
  intro Ω _ μ _ N M hcl v s₀ x
  have hv0 : 0 ≤ v := speed_nonneg hcl hα
  have hv1 : v ≤ 288 := speed_le hcl hα
  have hℓc : (((ℓ:ℕ):Time):ℝ) = ℓ := NNReal.coe_natCast ℓ
  obtain ⟨F₁,hF₁,hret⟩ := hret s₀ x
  let Y := A * ℓ
  let k := ⌈73*Y⌉₊
  have hY : (ℓ:ℝ) ≤ Y := le_mul_of_one_le_left (by linarith) hA
  have hk := (Nat.ceil_lt_add_one (show 0 ≤ 73*Y by linarith)).le
  let X := ℓ * I b
  obtain ⟨V,hV,hwin,hVp⟩ := win_set.{u} (v := v) (b := b) hcl (show 0 < Y by linarith)
    (hℓc.trans_le hY) (Nat.le_ceil (73*Y)) hF₁ (e₁ := ENNReal.ofReal (Real.exp (-(1.75*X))))
    (e₂ := ENNReal.ofReal (Real.exp (-(1.75*X)))) (by
      intro Ω' _ P' _ N' B' h'
      have g := hret Ω' P' N' B' h'
      dsimp only at g
      rw [congrFun (velocity_same h' hcl) 0] at g
      refine ⟨g.2.1,g.2.2.1.trans (le_of_eq ?_),g.2.2.2.trans (le_of_eq ?_)⟩ <;>
      · rw [hℓc]; congr 3; dsimp only [X]; ring)
  have hdeep : ((2*w+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-Y)) ≤
      ENNReal.ofReal (Real.exp (-(1.75*X))) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have g₁ : ((2*w+1 : ℕ):ℝ) ≤ Real.exp ℓ := by
      push_cast; linarith [Real.add_one_le_exp (ℓ:ℝ)]
    refine (mul_le_mul_of_nonneg_right g₁ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : ℓ * I b ≤ ℓ * CI := by gcongr
    dsimp only [Y, A, X]; linarith
  have hVe : μ {ω | fieldOf (N ω) (M ω) ∈ V} ≤ ENNReal.ofReal (4 * Real.exp (-(1.75*X))) := by
    refine hVp.trans ((add_le_add le_rfl (mul_le_mul' le_rfl hdeep)).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 4 = 4 by norm_num]
    ring
  have hF₁p : ENNReal.ofReal (Real.exp (-(1.2*X)) + Real.exp (-(1.2*X))) ≤
      μ {ω | fieldOf (N ω) (M ω) ∈ F₁} := by
    refine ENNReal.ofReal_le_of_le_toReal (le_trans ?_ (hret Ω μ N M hcl).1)
    rw [hℓc, show -(1.1 * ℓ * I b) = 0.1*X + -(1.2*X) by dsimp only [X]; ring, Real.exp_add,
      ← two_mul]
    gcongr
    linarith [Real.add_one_le_exp (0.1*X), show 10 ≤ X from X10]
  have has : s₀ ≤ s₀ + (ℓ:Time) := le_self_add
  have hF₁s := hF₁
  have hVs := hV
  rw [box_strip] at hF₁s hVs
  obtain ⟨U₁,hU₁,hU₁p,hU₁f⟩ := fresh_bound hcl has hF₁s hVs (Real.exp_pos _).le (Real.exp_pos _)
    hF₁p hVe
  let ε := b / (10^5 * (1+v))
  have hε : κ * b ≤ ε := by
    dsimp only [κ, ε]
    rw [one_div, inv_mul_eq_div]
    gcongr
    linarith
  have hκb : 0 < κ * b := mul_pos hκ hb
  have hε0 : 0 < ε := hκb.trans_le hε
  have hε1 : ε ≤ 1 := by
    refine (div_le_one (by positivity)).2 ?_
    nlinarith
  have hεD : κ^D₄ * b^D₄ ≤ ε^D₄ := by
    rw [← Real.mul_rpow hκ.le hb.le]; exact Real.rpow_le_rpow hκb.le hε hD₄.le
  obtain ⟨U₂,hU₂,hU₂p⟩ := hconn ε hε0 hε1 (ℓ:Time) (by
      rw [hℓc]
      have g₁ : ε^(-D₄) ≤ κ^(-D₄) * b^(-D₄) := by
        rw [← Real.mul_rpow hκ.le hb.le]
        exact Real.rpow_le_rpow_of_nonpos hκb hε (by linarith)
      have g₂ : b^(-D₄) ≤ b^(-D) :=
        Real.rpow_le_rpow_of_exponent_ge hb hb1 (by dsimp only [D]; linarith)
      calc C₄ * ε^(-D₄) ≤ C₄ * (κ^(-D₄) * b^(-D₄)) := by gcongr
        _ = C₄ * κ^(-D₄) * b^(-D₄) := by ring
        _ ≤ K * b^(-D) := by gcongr
        _ ≤ ℓ := hKℓ) (w+1) (by positivity) (by
      rw [hℓc]
      have g₁ := low (2+D₃) (by dsimp only [D]; linarith)
      have g₂ : 2*C₃ ≤ c₄*κ^2 * (b^(2+D₃) * ℓ) := by
        have := (div_le_iff₀ (by positivity)).1 (K₃.trans g₁)
        linarith
      have g₃ : 1 ≤ C₃ * b^(-D₃) := one_le_mul_of_one_le_of_one_le hC₃
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by linarith))
      have g₄ : b^(-D₃) * b^(2+D₃) = b^2 := by
        rw [← Real.rpow_add hb, ← Real.rpow_two]; congr 1; ring
      have p := Real.rpow_pos_of_pos hb (-D₃)
      calc (w:ℝ)+1 ≤ b^(-D₃) * (2*C₃) := by linarith
        _ ≤ b^(-D₃) * (c₄*κ^2 * (b^(2+D₃) * ℓ)) := by gcongr
        _ = c₄ * κ^2 * (b^(-D₃) * b^(2+D₃)) * ℓ := by ring
        _ = c₄ * (κ*b)^2 * ℓ := by rw [g₄]; ring
        _ ≤ c₄ * ε^2 * ℓ := by gcongr) s₀ x
  obtain ⟨hU₂p,hU₂c⟩ := hU₂p Ω μ N M hcl
  have hrad : (w:ℝ) + 4*k ≤ (297*A + C₄) * ((ℓ:Time):ℝ) := by
    rw [hℓc]
    have g₁ : (w:ℝ) ≤ ℓ := by linarith
    have g₂ : (ℓ:ℝ) ≤ A*ℓ := hY
    have g₃ : 0 ≤ C₄*ℓ := by positivity
    dsimp only [k, Y] at hk ⊢
    linarith
  have wide : ∀ {R : ℝ}, R ≤ (297*A + C₄) * ((ℓ:Time):ℝ) → ∀ p : Tag,
      box (s₀ + ℓ) ℓ x R p ⊆ box (s₀ + ℓ) ℓ x ((297*A + C₄) * ((ℓ:Time):ℝ)) p := fun hR p =>
    box_mono le_rfl (by rw [sub_self, abs_zero, zero_add]; exact hR) p
  have hF₁w := hF₁.mono (wide (le_trans (by
    have : (0:ℝ) ≤ k := k.cast_nonneg
    linarith) hrad))
  have hVw := hV.mono (wide hrad)
  have hU₁w := (show IsLocal (box (s₀ + ℓ) ℓ x (w + 4*k)) U₁ by rw [box_strip]; exact hU₁).mono
    (wide hrad)
  have hU₂w := hU₂.mono (wide (mul_le_mul_of_nonneg_right (show C₄ ≤ 297*A + C₄ by linarith)
    (NNReal.coe_nonneg _)))
  refine ⟨F₁ \ V,U₁ ∪ U₂,?_,hU₁w.union hU₂w,fun n B hn hq hf => hwin n B hn hq hf,?_,?_⟩
  · obtain ⟨S₁,m₁,rfl⟩ := hF₁w
    obtain ⟨S₂,m₂,rfl⟩ := hVw
    exact ⟨S₁ \ S₂,m₁.diff m₂,rfl⟩
  · refine (measure_union_le _ _).trans ((add_le_add hU₁p (ENNReal.le_ofReal_iff_toReal_le
      (measure_ne_top _ _) (by positivity) |>.2 hU₂p)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have eb := hEb b hb hb2
    let T := θ/2 * (b^D₄ * ℓ)
    have hT : 2*C₄ ≤ T := by
      have := (div_le_iff₀ hθ).1 (K₄.trans (low D₄ (by dsimp only [D]; linarith)))
      dsimp only [T]; linarith
    have z₁ : b^E * ℓ ≤ X/4 := by
      calc b^E * ℓ ≤ cI/4 * b^2 * ℓ := by gcongr; exact eb.1
        _ = ℓ * (cI * b^2) / 4 := by ring
        _ ≤ ℓ * I b / 4 := by gcongr; exact hIb.1
    have z₂ : b^E * ℓ ≤ T := by
      calc b^E * ℓ ≤ θ/2 * b^D₄ * ℓ := by gcongr; exact eb.2
        _ = T := by dsimp only [T]; ring
    rw [hℓc]
    refine le_trans (add_le_add le_rfl ?_) (bad_sum X10 z₁ hT z₂)
    have : 2*T ≤ c₄ * ε^D₄ * ℓ := by
      calc 2*T = c₄ * (κ^D₄ * b^D₄) * ℓ := by dsimp only [T, θ]; ring
        _ ≤ c₄ * ε^D₄ * ℓ := by gcongr
    gcongr
  · filter_upwards [hU₁f,hU₂c] with ω h₁ h₂ hω
    refine ⟨connected_mono (by linarith) (h₂ fun g => hω (.inr g)),?_⟩
    have g := h₁ fun g => hω (.inl g)
    have e : near x w = {z : ℤ | |z - x| ≤ (w:ℤ)} := by
      ext z; simp only [near, mem_ofPred_eq]; exact_mod_cast Iff.rfl
    rw [e] at g
    rw [hℓc, show -(1.2 * ℓ * I b) = -(1.2*X) by dsimp only [X]; ring]
    exact g

end TetrominoDeposition.Cell

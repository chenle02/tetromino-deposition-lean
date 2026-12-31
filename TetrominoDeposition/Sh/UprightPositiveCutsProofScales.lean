/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Adapted from Sh.PositiveCuts.Scales (SQ2). Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofRange
public import TetrominoDeposition.Sh.UprightPositiveCutsProofGrowth
public import TetrominoDeposition.Shells.Variables.ScaleRatios

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {g : ℝ → ℝ} {S : Scales} {ρ ζ c b e n r : ℝ} {d : Data}

lemma allowed_sites (hs : S.Physical g) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data, d.n = x → d.Allowed S 4 (1/4) →
      ∀ J : Bool, ∀ i, |((group d J).site i : ℝ)| ≤ (d.H : ℝ)^2 := by
  filter_upwards [eventually_ge_atTop S.t₀,(tendsto_rpow_atTop
    (show 0 < (1/2:ℝ) by norm_num)).eventually_ge_atTop (4*S.W S.t₀)] with x ht hw
  rintro d rfl hd
  have hn := hd.1
  have hn' := zero_lt_one.trans_le hn
  have ha : d.a ≤ 1/2 := by
    have h := hd.2.2.2.1.2
    have h' : eta S ≤ S.a := min_le_left _ _
    linarith [hs.ab,hs.b_lt]
  have hW := hs.W_pos hs.t₀_pos
  have hw' : S.W d.n ≤ d.n*S.W S.t₀ :=
    (hs.upperWidth le_rfl ht).trans
      (mul_le_mul_of_nonneg_right (div_le_self hn'.le hs.t₀_ge) hW.le)
  refine sites hd (hs.W_pos hn').le ?_
  calc _ ≤ 4 * d.n^(1/2:ℝ) * (d.n*S.W S.t₀) := by gcongr; exact (hs.W_pos hn').le
       _ = 4*S.W S.t₀ * (d.n^(1/2:ℝ)*d.n) := by ring
       _ ≤ d.n^(1/2:ℝ) * (d.n^(1/2:ℝ)*d.n) := by gcongr
       _ = d.n^2 := by rw [← mul_assoc,← Real.rpow_add hn']; norm_num; ring
       _ ≤ _ := by gcongr; exact hd.2.1

lemma cap_small (hs : S.Physical g) (hb : 0 < b) (he : 0 < e) (he' : e < S.a/2) :
    ∀ᶠ n : ℝ in atTop, ∀ r : ℝ, n^(1/2 : ℝ) ≤ r →
      S.t₀ ≤ r ∧ 6*cap b n ≤ n^(-e) * S.B r ∧ 1 ≤ S.B r ∧ 1 ≤ cap b n := by
  let K := S.t₀^S.a * S.R / S.B S.t₀
  have h₀ := hs.t₀_pos
  have h₁ := hs.R_pos
  have h₂ := hs.pos _ h₀
  have hK : 0 < K := by unfold K; positivity
  filter_upwards [eventually_ge_atTop 1,grows.eventually_ge_atTop 1,
    (tendsto_rpow_atTop (show 0 < (1/2:ℝ) by norm_num)).eventually_ge_atTop S.t₀,
    power_cap b (sub_pos.mpr he') (show 0 < 1/(6*K) by positivity)] with n hn hl ht hk
  intro r hr
  have hn' := zero_lt_one.trans_le hn
  have ht' := ht.trans hr
  have hp := h₀.trans_le ht'
  have hl' : 1 ≤ cap b n := Real.one_le_rpow hl hb.le
  have hpow : n^(S.a/2) ≤ K * S.B r := by
    have hh := hs.lowerRatio le_rfl ht'
    rw [Real.div_rpow hp.le h₀.le,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hh
    calc _ = (n^(1/2:ℝ))^S.a := by rw [← Real.rpow_mul hn'.le]; congr 1; ring
         _ ≤ r^S.a := Real.rpow_le_rpow (by positivity) hr hs.a_pos.le
         _ ≤ K*S.B r := by
           unfold K
           rw [div_mul_eq_mul_div,le_div_iff₀ h₂]
           linarith
  have h : 6*cap b n ≤ n^(-e) * S.B r := by
    rw [show S.a/2-e = S.a/2+(-e) by ring,Real.rpow_add hn'] at hk
    calc _ ≤ 6*(1/(6*K) * (K*S.B r*n^(-e))) := by
            refine mul_le_mul_of_nonneg_left (hk.trans ?_) (by norm_num)
            gcongr
         _ = _ := by field_simp
  have hu : n^(-e) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  exact ⟨ht',h,by linarith [mul_le_of_le_one_left (hs.pos r hp).le hu],hl'⟩

lemma diameter_small (hs : S.Physical g) (hc : 0 < c)
    (he : e ≤ c-ζ-ρ/2) (hd : Regime S ρ ζ d) (ht : S.t₀ ≤ r)
    (hr : d.n^(1-ρ/2) ≤ r) (hr' : r ≤ d.n) :
    (d.H : ℝ)^(-c) * S.W d.H ≤ d.n^(-e) * S.W r := by
  have hn := hd.1.1
  have hn' := zero_lt_one.trans_le hn
  have hT := hd.1.2.1
  have ht' := hn'.trans_le hT
  have hw := hs.W_pos (hs.t₀_pos.trans_le ht)
  calc _ ≤ d.n^(-c) * ((d.H / r : ℝ) * S.W r) := by
          refine mul_le_mul ?_ (hs.upperWidth ht (hr'.trans hT)) (hs.W_pos ht').le (by positivity)
          rw [Real.rpow_neg ht'.le, Real.rpow_neg hn'.le]
          gcongr
       _ ≤ d.n^(-c) * ((d.n^(1+ζ) / d.n^(1-ρ/2)) * S.W r) := by
          rw [hd.2.1.1]; gcongr
       _ ≤ _ := by
          rw [← mul_assoc,← Real.rpow_sub hn',← Real.rpow_add hn']
          gcongr; linarith

lemma small_scales (hs : S.Physical g) (hc : 0 < c) (hb : 0 < b) (he : 0 < e)
    (he' : e < S.a/2) (he'' : e ≤ c-ζ-ρ/2) (hr : 0 < ρ) (hρ : ρ < 1/2) :
    ∀ᶠ n : ℝ in atTop, ∀ d : Data, d.n = n → Regime S ρ ζ d →
      6*cap b n ≤ S.B ((d.H : ℝ)^(3/4 : ℝ)) ∧
      ∀ j ∈ scales ρ n, cap b n ≤ n^(-e)*S.B (radius j) ∧
        (d.H : ℝ)^(-c) * S.W d.H + 3 ≤ 2*n^(-e)*S.W (radius j) := by
  filter_upwards [cap_small hs hb he he'] with x hx
  rintro d rfl hd
  have hn := hd.1.1
  have hn' := zero_lt_one.trans_le hn
  constructor
  · have ht : d.n^(1/2:ℝ) ≤ (d.H : ℝ)^(3/4:ℝ) := by
      refine (Real.rpow_le_rpow_of_exponent_le hn (show (1/2:ℝ) ≤ 3/4 by norm_num)).trans ?_
      exact Real.rpow_le_rpow hn'.le hd.1.2.1 (by norm_num)
    obtain ⟨_,h,h',_⟩ := hx _ ht
    exact h.trans (mul_le_of_le_one_left (zero_le_one.trans h')
      (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)))
  · intro j hj
    obtain ⟨hl,hu,hr'⟩ := radius_bounds hr hρ hn hj
    obtain ⟨ht,h,h',hk⟩ := hx _ hr'
    have hw : S.B (radius j) ≤ S.W (radius j) := by
      change _ ≤ S.B (radius j)^2
      nlinarith
    have h₁ := diameter_small hs hc he'' hd ht hl hu
    have h₂ := h.trans (mul_le_mul_of_nonneg_left hw (by positivity))
    exact ⟨by linarith,by linarith⟩

end TetrominoDeposition.Sh.Upright.Refill.First

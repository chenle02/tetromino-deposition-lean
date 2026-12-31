/- Le Chen. I12b. Uniform scales adapted from CutMass.Motion.Scales and Comparison. -/
module

public import TetrominoDeposition.Sh.UprightEarly.Core
public import TetrominoDeposition.Exchange.CutsScales

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

open Graphical Shells
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

namespace Motion

variable {g : ℝ → ℝ} {S : Scales} {n C₀ c₀ s t u₀ D J : ℝ} {d : Data}

/-- Arbitrary fixed powers of a logarithm with polynomial horizon. -/
lemma log_small (A b : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, A * (Real.log x)^b < x^e := by
  have h := (isLittleO_log_rpow_rpow_atTop b he).bound
    (show 0 < (|A|+1)⁻¹ by positivity)
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℝ)] with x hx hl h₀
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.norm_of_nonneg (by positivity)] at hx
  have hp : 0 < Real.log x := by linarith
  calc A * Real.log x ^ b < (|A|+1) * Real.log x ^ b :=
         mul_lt_mul_of_pos_right (by linarith [le_abs_self A]) (by positivity)
       _ ≤ (|A|+1) * ((|A|+1)⁻¹ * x^e) := by gcongr
       _ = x^e := by field_simp

lemma log_bound (hn : 3 ≤ n) (ht : 0 ≤ t) (htu : t ≤ n^u₀) (hu : 0 ≤ u₀) :
    Real.log (2+t) ≤ (u₀+1)*Real.log n := by
  have hn' : 0 < n := by linarith
  have ha := Real.one_le_rpow (show 1 ≤ n by linarith) hu
  calc Real.log (2+t) ≤ Real.log (n^(u₀+1)) := by
         apply Real.log_le_log (by positivity)
         rw [Real.rpow_add hn', Real.rpow_one]
         nlinarith
       _ = _ := Real.log_rpow hn' _

lemma width_one (hs : S.Physical g) (hb : 1 ≤ S.B s) (hs' : 0 < s)
    (ht : s ≤ t) : 1 ≤ S.W t :=
  one_le_pow₀ (hb.trans (hs.mono hs' (hs'.trans_le ht) ht))

/-- Uniform in the dyadic radius once it is above a fixed power of n.
No assumption on the normalization of B at the physical cutoff. -/
lemma allowance (hs : S.Physical g) (hC : 2 ≤ C₀) (hD : 1 ≤ D)
    (he : 0 < u₀) :
    ∀ᶠ n : ℝ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ n^C₀ → ∀ r : ℝ, n^u₀ ≤ r →
      1 ≤ S.B r ∧ Real.log (2+t)^D ≤ S.B r := by
  have h₀ := zero_lt_one.trans_le hs.t₀_ge
  have hR := zero_lt_one.trans_le hs.R_ge
  have hb := hs.pos _ h₀
  let A := (S.t₀^S.a * S.R) / S.B S.t₀
  have ha : 0 < A := by unfold A; positivity
  filter_upwards [eventually_ge_atTop (3:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop he).eventually_ge_atTop S.t₀,
    log_small (A*(C₀+1)^D) D (mul_pos he hs.a_pos)] with n hn hl ht hp
  intro t ht₀ ht₁ r hr
  have hn' : 0 < n := by linarith
  have hr' := ht.trans hr
  have hr₀ := h₀.trans_le hr'
  have hk := (div_le_div_iff₀ hR hb).mp (hs.ratios _ _ le_rfl hr').1
  rw [Real.div_rpow hr₀.le h₀.le] at hk
  have hc : r^S.a ≤ A * S.B r := by
    unfold A
    have hx := Real.rpow_pos_of_pos h₀ S.a
    field_simp at hk ⊢
    linarith
  have hlog := log_bound hn ht₀ ht₁ (by linarith)
  have hx : 1 ≤ (C₀+1)*Real.log n := by nlinarith
  have hy : ((C₀+1)*Real.log n)^D ≤ S.B r := by
    apply le_of_mul_le_mul_left _ ha
    rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
    rw [Real.rpow_mul hn'.le] at hp
    exact (hp.le.trans (Real.rpow_le_rpow (by positivity) hr hs.a_pos.le)).trans hc
  exact ⟨(Real.one_le_rpow hx (by linarith)).trans hy,
    (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog (by linarith)).trans hy⟩

def scaleLog (n T C₀ J s : ℝ) : ℝ :=
  J * Real.log n + Real.log (2+T/s) + Real.log (2+n^(C₀+1))

lemma log_window (hd : d.Allowed S C₀ c₀) (hC : 2 ≤ C₀) (hn : 3 ≤ d.n)
    (hj : 1 ≤ J * Real.log d.n) (hs : 1 ≤ s) :
    scaleLog d.n d.H C₀ J s ∈ Icc 1 ((J+2*C₀+3)*Real.log d.n) := by
  have hs' : 0 < s := by linarith
  have hn' := hd.1
  have ht : 0 ≤ (d.H : ℝ) := d.H.2
  have h₁ := log_bound hn (div_nonneg ht hs'.le)
    ((div_le_self ht hs).trans hd.2.2.1) (by linarith)
  have h₂ := log_bound hn (show 0 ≤ d.n^(C₀+1) by positivity) le_rfl (by linarith)
  unfold scaleLog
  have hpos {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.log (2+x) :=
    Real.log_nonneg (by linarith)
  constructor
  · exact hj.trans ((le_add_of_nonneg_right (hpos (div_nonneg ht hs'.le))).trans
      (le_add_of_nonneg_right (hpos (by positivity))))
  · exact (add_le_add (add_le_add le_rfl h₁) h₂).trans_eq (by ring)

lemma cutoff {e C L : ℝ} (he : 0 < e) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (h₀ : 2 ≤ C₀) (hJ : 0 < J) :
    ∀ᶠ n : ℝ in atTop, ∀ l ∈ Icc (1:ℝ) ((J+2*C₀+3)*Real.log n), C*l^L < n^e := by
  filter_upwards [log_small (C * (J+2*C₀+3)^L) L he, eventually_ge_atTop (1:ℝ)]
    with n hn hx
  intro l hl
  rw [mul_assoc, ← Real.mul_rpow (by linarith) (Real.log_nonneg hx)] at hn
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (zero_le_one.trans hl.1) hl.2 hL) hC) hn

variable {g : ℝ → ℝ} {S : Scales} {ε C₀ c₀ C D J p L n e : ℝ} {d : Data}

lemma exponent (hs : S.Physical g) (he : 0 < ε) (hd : d.Allowed S C₀ c₀)
    (ha : d.a ≤ eta S * ε / 2) : d.a ≤ S.a * min (ε/2) (1/2) := by
  have hη : eta S ≤ S.a := min_le_left _ _
  rcases le_total (ε/2) (1/2) with h|h
  · rw [min_eq_left h]; nlinarith
  rw [min_eq_right h]
  linarith [hd.2.2.2.1.2,hs.a_pos]

def window (e n : ℝ) := 2*n^(1-e)

lemma window_size (S : Scales) (he : 0 < e) (he' : e ≤ 1/2) :
    ∀ᶠ x : ℝ in atTop, S.t₀ ≤ x^(1-e) ∧ window e x ≤ x := by
  filter_upwards [(tendsto_rpow_atTop he).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (show 0 < 1-e by linarith)).eventually_ge_atTop S.t₀,
    eventually_gt_atTop (0:ℝ)] with x hx ht hx'
  refine ⟨ht,(mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^(1-e))).trans_eq ?_⟩
  rw [← Real.rpow_add hx']; simp

lemma comparison (hs : S.Physical g) (he : 0 < e) (hC : 1 ≤ C) (hp : 1 ≤ p)
    (h₀ : 2 ≤ C₀) (hc : 0 < c₀) (hJ : 0 < J) :
    ∀ᶠ x : ℝ in atTop, S.t₀ ≤ x → S.t₀ ≤ window e x →
      ∀ a : ℝ, a ≤ S.a*e → ∀ l ∈ Icc (1:ℝ) ((J+2*C₀+3)*Real.log x),
      2 * (C * S.W (window e x) * l^p) + S.W (window e x) <
        c₀ * x^(-a) * S.W x := by
  let K := 2*(4:ℝ)^S.a*S.R^2
  have hR := zero_lt_one.trans_le hs.R_ge
  have hk : 0 < K := by unfold K; positivity
  filter_upwards [cutoff (C := (2*C+1)*K/c₀) (L := p) (mul_pos hs.a_pos he)
    (by positivity) (by linarith) h₀ hJ] with x hx
  intro ht hw a ha l hl
  have hx' := hs.t₀_ge.trans ht
  have hx₀ := zero_lt_one.trans_le hx'
  have hw₀ := zero_lt_one.trans_le (hs.t₀_ge.trans hw)
  have hw' : 0 < S.W (window e x) := pow_pos (hs.pos _ hw₀) 2
  have hp' := Real.one_le_rpow hl.1 (show 0 ≤ p by linarith)
  have hwid : x^(2*(S.a*e))*S.W (window e x) ≤ K * S.W x :=
    Exchange.Early.width_early hs ht hw he
  have hc' := hx l hl
  rw [div_mul_eq_mul_div,div_lt_iff₀ hc] at hc'
  apply lt_of_mul_lt_mul_left _ hk.le
  calc
    _ ≤ ((2*C+1)*K*l^p)*S.W (window e x) := by
        nlinarith only [mul_nonneg (mul_nonneg hk.le hw'.le) (sub_nonneg.mpr hp')]
    _ < (x^(S.a*e)*c₀)*S.W (window e x) := mul_lt_mul_of_pos_right hc' hw'
    _ ≤ c₀*x^(-a) * (x^(2*(S.a*e))*S.W (window e x)) := by
        have h := Real.rpow_le_rpow_of_exponent_le hx' (show S.a*e ≤ -a+2*(S.a*e) by linarith)
        rw [Real.rpow_add hx₀] at h
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hc.le) hw'.le).trans_eq
          (by ring)
    _ ≤ c₀*x^(-a)*(K*S.W x) := mul_le_mul_of_nonneg_left hwid (by positivity)
    _ = _ := by ring

lemma face_time {t : ℝ} (ht : t ∈ Icc 0 (d.H : ℝ)) (e : Bool) :
    time (atLayer d t e) = t - d.H := by
  have h : t.toNNReal ≤ d.H := Real.toNNReal_le_iff_le_coe.mpr ht.2
  cases e <;> change -((d.H - t.toNNReal : Time) : ℝ) = _ <;>
    rw [NNReal.coe_sub h, Real.coe_toNNReal _ ht.1] <;> ring

end Motion

end TetrominoDeposition.Sh.Upright.Cuts

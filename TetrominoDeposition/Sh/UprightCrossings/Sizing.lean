/-
Le Chen. T:sh-order, I13e–g. D2. Quantitative separation from the physical scale ratios.
Book, Chapter 20. Adapts Sh.AnchorCrossings.Sizing.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Geometry
public import TetrominoDeposition.Shells.Lines.Sizes
public import TetrominoDeposition.Shells.Variables.SpeedRatioClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells Filter
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree More Allowed)
namespace Panels

variable {p : Panels} {l : Datum} {c C δ : ℝ}

open Variables (Scales)
variable {S : Scales} {g : ℝ → ℝ} {s r d D A : ℝ}

lemma panels_ratio (hS : S.Physical g) (hs : S.t₀ ≤ s) (n : ℕ) (hn : 1 ≤ n) :
    S.B (n*s) ∈ Ioc 0 (n*S.B s) := by
  have hs' := hS.t₀_pos.trans_le hs
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := le_mul_of_one_le_left hs'.le hn'
  have h₁ := (hS.ratios _ _ hs h).2.2
  rw [mul_div_cancel_right₀ _ hs'.ne',div_le_iff₀ (hS.pos _ hs')] at h₁
  exact ⟨hS.pos _ (hs'.trans_le h),h₁.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩) (hS.pos _ hs').le)⟩

lemma log_budget (hC : 5 ≤ C) (hA : 1 ≤ A) (hD : 2 ≤ D) {K : ℕ}
    (hk : Real.exp 1 ≤ (K:ℝ)) {b : Budget}
    (hL : b.L = C*Real.log (2*K:ℝ)^C) :
    C ≤ b.L ∧ b.L+A+D+1 ≤ (C+A+D+1)*(1+Real.log (2*K:ℝ))^⌈C⌉₊ := by
  have hk' := (Real.exp_pos 1).trans_le hk
  have hlog : 1 ≤ Real.log (2*K:ℝ) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have hc : 0 ≤ C := by linarith
  have hx : 1 ≤ (1+Real.log (2*K:ℝ))^⌈C⌉₊ := one_le_pow₀ (by linarith)
  have hy : Real.log (2*K:ℝ)^C ≤ (1+Real.log (2*K:ℝ))^⌈C⌉₊ := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by linarith) (by linarith) hc).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil C))
  rw [hL]
  refine ⟨le_mul_of_one_le_right hc (Real.one_le_rpow hlog hc),?_⟩
  linarith only [mul_le_mul_of_nonneg_left hy hc,le_mul_of_one_le_right
    (show 0 ≤ A+D+1 by linarith) hx]

lemma fit_scale (hS : S.Physical g) (hd : 0 < d) (hd' : d ≤ 1)
    (hD : 2 ≤ D) (hδ : δ ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hC : 5 ≤ C) (hA : 1 ≤ A) :
    ∀ᶠ K : ℕ in atTop, 0 < K ∧ ∀ᶠ r : ℝ in atTop,
      S.t₀ ≤ d*r/K ∧ ∀ (a : ℝ) (z : ℤ) (v : ℝ) (b : Budget),
      b.L = C*Real.log (2*K:ℝ)^C → b.H false ≤ b.R₁ → b.H true ≤ b.R₂ →
        (Panels.mk ⟨S,v,r,d,D,a,z⟩ K b A).Fit c C δ := by
  filter_upwards [Lines.panel_small hS hd hd' ⌈C⌉₊ (C+A+D+1)
      (show 0 < δ/10 from div_pos hδ.1 (by norm_num)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (D^2/d)] with K hp hk hsq
  have hK := hp.1
  have hk' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hs : Tendsto (fun r : ℝ => d*r/K) atTop atTop :=
    (tendsto_id.const_mul_atTop hd).atTop_div_const hk'
  refine ⟨hK,?_⟩
  filter_upwards [hs.eventually_ge_atTop S.t₀,eventually_gt_atTop 0,
    ((Variables.tendsto_of_physical hS).comp hs).eventually_ge_atTop 1] with r hr hr' hw
  let s := d*r/K
  have hs₁ : 0 < s := hS.t₀_pos.trans_le hr
  have hs₂ : s ≤ r := (div_le_self (mul_nonneg hd.le hr'.le)
    (show (1:ℝ) ≤ K by exact_mod_cast hK)).trans (mul_le_of_le_one_left hr'.le hd')
  have hb : 1 ≤ S.B s := hw
  have hb' := hS.pos r hr'
  have hbs := hS.pos s hs₁
  refine ⟨hr,?_⟩
  intro a z v b hL hR₁ hR₂
  obtain ⟨h₁,h₂⟩ := log_budget hC hA hD hk hL
  change (1+b.L)^2 ≤ b.R₁ at hR₁
  have h₃ : 1 ≤ b.L := by linarith
  have h₄ : 1 ≤ b.R₁ := by nlinarith
  refine ⟨hd,hr',hK,hD,hδ.2.le,hs₁,?_,sq_pos_of_pos hb',
    Lines.width_ratio hS hr hs₂ (by change s = r*(d/K); unfold s; ring),
    hA,h₃,?_,hbs,hb',panels_ratio hS hr,?_,hc,hC,?_,hR₁,hR₂⟩
  · exact one_le_pow₀ hb
  · have h₅ := (mul_le_mul_of_nonneg_right h₂ hbs.le).trans (hp.2 r hr)
    have h₆ : S.B s ≤ S.B r := hS.mono hs₁ hr' hs₂
    change (b.L+A+D+1)*(S.B s)^2 ≤ δ/10*(S.B r)^2
    rw [sq,sq,← mul_assoc,← mul_assoc]
    exact mul_le_mul h₅ h₆ hbs.le (mul_nonneg (by linarith [hδ.1]) hb'.le)
  · have h₅ : D ≤ Real.sqrt (d*K) := Real.le_sqrt_of_sq_le
      (by rw [mul_comm]; exact (div_le_iff₀ hd).mp hsq)
    have h₆ := (mul_le_mul_of_nonneg_right h₅ hb'.le).trans (Lines.saving_large hS hd hd' hK hr)
    change D*S.B r ≤ b.R₁*S.B s*K
    rw [mul_comm _ (K:ℝ)]
    exact h₆.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hbs.le h₄) hk'.le)
  · change C*b.L ≤ b.R₁
    nlinarith

end Panels

end TetrominoDeposition.Sh.Upright.Crossing

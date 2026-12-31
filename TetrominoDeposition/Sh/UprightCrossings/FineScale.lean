/-
Le Chen. T:sh-order, I13e–g. D3. Choose the short fraction, then the panel count, then
the raw scale. Book, Chapter 20. Adapts Sh.AnchorCrossings.FineScale.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Budget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells Shells.CuttingPlanarity
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree More Allowed)
namespace Panels

variable {p : Panels} {l : Datum} {c C δ : ℝ}

variable {e H : ℝ} {k : ℕ} {z : Fin k → Datum}

open Variables (Scales)
open Filter
variable {g : ℝ → ℝ} {θ : ℝ}

variable {S : Scales} {d D A J : ℝ}

lemma fine_scale (hS : S.Physical g) (hd : 0 < d) (hd' : d ≤ 1)
    (hD : 2 ≤ D) (hδ : δ ∈ Ioo (0:ℝ) 1) (hH : D+1 < H) (he : e ∈ Ioo 0 (δ/20))
    (hc : 0 < c) (hC : 5 ≤ C) (hA : 1 ≤ A) (hJ : 1 ≤ J) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ K : ℕ in atTop, 0 < K ∧ ∀ᶠ r : ℝ in atTop,
      S.t₀ ≤ d*r/K ∧ ∀ (a : ℝ) (z : ℤ) (v : ℝ) (b : Budget),
      b.L = C*Real.log (2*K:ℝ)^C → b.H false ≤ b.R₁ → b.H true ≤ b.R₂ →
      b.R₂ ≤ J*(1+Real.log (2*K:ℝ))^J →
        let p := Panels.mk ⟨S,v,r,d,D,a,z⟩ K b A
        p.Fine c C δ e H θ ∧ 10*H ≤ p.gain ∧ p.gain ≤ 4*b.R₁*K := by
  have hm : 0 < H+2*D+11 := by linarith
  have hD' : 0 < D := by linarith
  have he' := he.1
  obtain ⟨θ₀,h₀,-,hs⟩ := Lines.short_scale hS (show 0 < c*(e/4)/(H+2*D+11) by positivity)
  let θ := min θ₀ (min (1/4) (e/8/D))
  have ht : 0 < θ := by unfold θ; positivity
  have ht₁ : θ < 1/2 := by
    exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have ht₂ : D*θ ≤ e/8 := by
    rw [mul_comm]
    exact (le_div_iff₀ hD').mp ((min_le_right _ _).trans (min_le_right _ _))
  let F := max ((H+2*D+11)/θ) (10*H)
  refine ⟨θ,ht,?_⟩
  filter_upwards [fit_scale hS hd hd' hD hδ hc hC hA,
    Lines.width_small hS hd hd' (A+D+2) (show 0 < e/4 by positivity),
    Lines.panel_small hS hd hd' ⌈J⌉₊ (10*J) (show 0 < e/2 by positivity),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (F^2/d)]
    with K hf hw hp hk
  have hsq : F ≤ Real.sqrt (d*K) :=
    Real.le_sqrt_of_sq_le (by rw [mul_comm]; exact (div_le_iff₀ hd).mp hk)
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hf.1
  have hlog : 1 ≤ 1+Real.log (2*K:ℝ) :=
    le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  refine ⟨hf.1,?_⟩
  filter_upwards [hf.2] with r hr
  refine ⟨hr.1,?_⟩
  intro a z v b hL h₁ h₂ h₃
  have f := hr.2 a z v b hL h₁ h₂
  refine f.d3_budget hS hr.1 hd' hH he ht ht₁ ht₂ ((le_max_left _ _).trans hsq)
    ((le_max_right _ _).trans hsq) (hw.2 r hr.1) ?_ ?_
  · have hj : b.R₂ ≤ J*(1+Real.log (2*K:ℝ))^⌈J⌉₊ := by
      rw [← Real.rpow_natCast]
      exact h₃.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hlog (Nat.le_ceil J)) (by linarith))
    have hb : 0 < S.B (d*r/K) := f.hB
    change 10*b.R₂*S.B (d*r/K) ≤ e/2*S.B r
    linarith only [hp.2 r hr.1,mul_le_mul_of_nonneg_right hj hb.le]
  · intro T hT hTr
    apply hs r T hT
    have hr' : 0 < r := f.hr
    have ht' : θ ≤ θ₀ := min_le_left _ _
    exact hTr.trans (mul_le_mul_of_nonneg_right (by linarith) hr'.le)

end Panels

end TetrominoDeposition.Sh.Upright.Crossing

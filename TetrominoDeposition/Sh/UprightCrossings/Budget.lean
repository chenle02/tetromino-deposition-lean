/-
Le Chen. T:sh-order, I13e–g. D3. Scale separation for the given error, including the
saving bounds. Book, Chapter 20. Adapts Sh.AnchorCrossings.Budget.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Gap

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

lemma Fit.d3_budget (f : p.Fit c C δ) (hS : p.S.Physical g) (ht : p.S.t₀ ≤ p.s)
    (hd : p.d ≤ 1) (hH : p.D+1 < H) (he : e ∈ Ioo 0 (δ/20)) (ht₁ : 0 < θ)
    (ht₂ : θ < 1/2) (ht₃ : p.D*θ ≤ e/8)
    (hs : (H+2*p.D+11)/θ ≤ Real.sqrt (p.d*p.K))
    (hg : 10*H ≤ Real.sqrt (p.d*p.K))
    (hb : (p.Dbox+p.D+2)*p.w ≤ e/4*p.S.W p.r)
    (hsmall : 10*p.b.R₂*p.S.B p.s ≤ e/2*p.S.B p.r)
    (hshort : ∀ T : ℝ, p.S.t₀ ≤ T → T ≤ 2*θ*p.r →
      p.S.B T ≤ c*(e/4)/(H+2*p.D+11)*p.S.B p.r) :
    p.Fine c C δ e H θ ∧ 10*H ≤ p.gain ∧ p.gain ≤ 4*p.b.R₁*p.K := by
  have hR : 1 ≤ p.b.R₁ := by nlinarith [f.hR,f.hL]
  have hL : p.b.L ≤ p.b.R₁ := by nlinarith [f.hR]
  have hK : 0 < (p.K:ℝ) := Nat.cast_pos.mpr f.hK
  have hr : p.s ≤ p.r := by
    unfold s
    exact (div_le_self (mul_nonneg f.hd.le f.hr.le)
      (show (1:ℝ) ≤ p.K by exact_mod_cast f.hK)).trans (mul_le_of_le_one_left f.hr.le hd)
  have h₀ : Real.sqrt (p.d*p.K)*p.S.B p.r ≤ p.K*p.S.B p.s :=
    Lines.saving_large hS f.hd hd f.hK ht
  have h₁ := le_mul_of_one_le_left (mul_nonneg hK.le f.hB.le) hR
  have h₂ : p.cap H+2*p.rate ≤ (H+2*p.D+11)*p.S.B p.r := by
    have hu : 8*p.b.R₁ ≤ 10*p.b.R₂ := by linarith [f.hR']
    unfold cap rate
    linarith only [mul_le_mul_of_nonneg_right hu f.hB.le,hsmall,
      mul_le_mul_of_nonneg_right (show e/2 ≤ 1 by linarith [he.2,f.hδ]) f.hBr.le]
  refine ⟨⟨f,he.1,he.2,hH,hd,hb,?_,ht₁,ht₂,ht₃,h₂.trans ?_,?_⟩,?_,?_⟩
  · unfold loss toll
    linarith only [mul_le_mul_of_nonneg_right
      (show 6*p.b.R₂+4*p.b.L ≤ 10*p.b.R₂ by linarith [f.hR']) f.hB.le,hsmall]
  · have ht' := mul_le_mul_of_nonneg_right ((div_le_iff₀ ht₁).mp hs) f.hBr.le
    have hu := mul_le_mul_of_nonneg_right (h₀.trans h₁) ht₁.le
    have hn := mul_nonneg f.unit_pos.le (mul_nonneg ht₁.le hK.le)
    linarith only [ht',hu,hn]
  · intro n hn hn'
    have h₃ : p.S.t₀ ≤ n*p.s :=
      ht.trans (le_mul_of_one_le_left f.hs.le (by exact_mod_cast hn))
    have h₄ : (n:ℝ)*p.s ≤ 2*θ*p.r := by
      have h₅ : θ*p.K*p.s = θ*p.d*p.r := by unfold s; field_simp
      linarith only [mul_le_mul_of_nonneg_right hn' f.hs.le,h₅,
        mul_le_mul_of_nonneg_left (show p.d ≤ 2 by linarith) (mul_nonneg ht₁.le f.hr.le)]
    have hm : 0 < H+2*p.D+11 := by linarith [f.hD]
    have h₅ := mul_le_mul_of_nonneg_left (hshort _ h₃ h₄) hm.le
    rw [← mul_assoc,mul_div_cancel₀ _ hm.ne'] at h₅
    change _ ≤ c*(e/4)*p.S.B p.r^2
    linarith only [mul_le_mul_of_nonneg_right h₂ (f.span n hn).1.le,
      mul_le_mul_of_nonneg_right h₅ f.hBr.le]
  · unfold gain
    rw [le_div_iff₀ f.hBr]
    linarith only [mul_le_mul_of_nonneg_right hg f.hBr.le,h₀,h₁,
      mul_nonneg f.unit_pos.le hK.le]
  · unfold gain
    rw [div_le_iff₀ f.hBr]
    exact mul_le_mul_of_nonneg_left (hS.mono f.hs f.hr hr)
      (by have := f.rpos; positivity)

end Panels

end TetrominoDeposition.Sh.Upright.Crossing

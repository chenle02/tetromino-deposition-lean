/-
Le Chen. T:sh-order, I13e–g. D3. The group offset and the losses from the two outside
pieces. Book, Chapter 20. Adapts Sh.AnchorCrossings.Errors.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Gap
public import TetrominoDeposition.Sh.UprightCrossings.Group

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

variable {θ : ℝ}

def allowance (p : Panels) := (p.D+1)*p.S.B p.r

lemma Fine.loss_le (f : p.Fine c C δ e H θ) : 0 ≤ p.loss ∧ p.loss + 2*p.toll ≤ p.S.B p.r := by
  have h : 0 < e := f.he
  have h₁ : 0 ≤ p.b.R₂ := by linarith [f.rpos,f.hR']
  exact ⟨mul_nonneg (by linarith [f.hL]) f.hB.le,f.small.trans
    (mul_le_of_le_one_left f.hBr.le (by linarith [f.relax,f.hδ]))⟩

lemma Fine.room_cap (f : p.Fine c C δ e H θ) :
    p.allowance ≤ p.cap H ∧ H*p.S.B p.r + 2*p.toll + 2*p.allowance < p.cap H := by
  have ht : 2*p.toll ≤ p.S.B p.r := by linarith [f.loss_le.1,f.loss_le.2]
  unfold allowance cap
  exact ⟨mul_le_mul_of_nonneg_right (by linarith [f.hD,f.hH]) f.hBr.le,
    by linarith [f.hBr]⟩

lemma Fit.fraction (f : p.Fit c C δ) {a b : ℕ} (hab : a ≤ b) (hb : b < p.K) :
    0 ≤ ((b:ℝ)-a+1)/p.K ∧ ((b:ℝ)-a+1)/p.K ≤ 1 := by
  have ha : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hb' : (b:ℝ)+1 ≤ p.K := by exact_mod_cast hb
  exact ⟨div_nonneg (by linarith) (by positivity),
    (div_le_one (Nat.cast_pos.mpr f.hK)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) a])⟩

lemma Fine.coarse (f : p.Fine c C δ e H θ) (hl : p.Admits l)
    {a b : ℕ} (hab : a ≤ b) (hb : b < p.K) :
    -p.allowance ≤ l.2.2*p.S.B p.r/p.K*((b:ℝ)-a+1)-p.loss := by
  obtain ⟨h₁,h₂⟩ := f.fraction hab hb
  have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp hl.2.2.2).1 h₁
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ p.D by linarith [f.hD])
  have h₅ : -p.D ≤ l.2.2*(((b:ℝ)-a+1)/p.K) := by linarith
  have ht : 0 ≤ p.toll := f.unit_nonneg
  rw [div_mul_eq_mul_div]
  unfold allowance
  have he : l.2.2*p.S.B p.r*((b:ℝ)-a+1)/p.K =
      l.2.2*(((b:ℝ)-a+1)/p.K)*p.S.B p.r := by ring
  linarith only [he,mul_le_mul_of_nonneg_right h₅ f.hBr.le,f.loss_le.2,ht]

lemma Fine.accurate (f : p.Fine c C δ e H θ) (hl : p.Admits l)
    {a b : ℕ} (hab : a ≤ b) (hb : b < p.K)
    (ha : (a:ℝ)+1 ≤ θ*p.K) (ht : (p.K:ℝ)-b ≤ θ*p.K) :
    (l.2.2-e)*p.S.B p.r ≤ l.2.2*p.S.B p.r/p.K*((b:ℝ)-a+1)-p.loss-2*p.toll := by
  have hk : 0 < (p.K:ℝ) := Nat.cast_pos.mpr f.hK
  let x := ((b:ℝ)-a+1)/p.K
  have hh : 0 ≤ 1-x := sub_nonneg.mpr (f.fraction hab hb).2
  have h₁ : 1-x ≤ 2*θ := by
    rw [sub_le_comm]
    exact (le_div_iff₀ hk).mpr (by linarith)
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hl.2.2.2).2 hh
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ p.D by linarith [f.hD])
  have h₄ : l.2.2-e/2 ≤ l.2.2*x := by linarith [f.slope,f.he]
  have he : l.2.2*p.S.B p.r/p.K*((b:ℝ)-a+1) = l.2.2*x*p.S.B p.r := by unfold x; ring
  linarith only [he,mul_le_mul_of_nonneg_right h₄ f.hBr.le,f.small]

end Panels

end TetrominoDeposition.Sh.Upright.Crossing

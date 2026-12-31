/-
Le Chen. T:sh-order, I13e–g. D3. Adjusted price of an unaltered interval, including a gap
within one panel. Book, Chapter 20. Adapts Sh.AnchorCrossings.Gap.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Placed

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
variable {θ : ℝ} {X : Clock} {j n : ℕ} {r : History} {t : ℝ}

structure Span (p : Panels) (j n : ℕ) (r : History) : Prop where
  pos : 1 ≤ n
  stop : j+n ≤ p.K
  left : before (p.face j) ≤ r.first
  right : r.last ≤ after (p.face (j+n))

lemma Span.within (h : p.Span j n r) {a b : Layer} (ha : r.first ≤ a) (hb : b ≤ r.last) :
    p.Span j n (r.restrict a b) :=
  ⟨h.pos,h.stop,h.left.trans ha,hb.trans h.right⟩

lemma Span.bounds (h : p.Span j n r) (f : p.Fit c C δ) :
    p.a ≤ time r.first ∧ time r.last ≤ p.a+p.d*p.r := by
  have ha : p.a ≤ p.face j := by
    simpa [face] using (face_mono f.hs).monotone (Nat.zero_le j)
  exact ⟨ha.trans (Interior.time_mono h.left),(Interior.time_mono h.right).trans (f.le_end h.stop)⟩

lemma Fit.toll_le (f : p.Fit c C δ) : p.toll ≤ p.b.R₁*p.S.B p.s :=
  mul_le_mul_of_nonneg_right (show p.b.L ≤ p.b.R₁ by nlinarith [f.hR]) f.hB.le

lemma Fit.unit_pos (f : p.Fit c C δ) : 0 < p.b.R₁*p.S.B p.s :=
  lt_of_lt_of_le (mul_pos (show 0 < p.b.L by linarith [f.hL]) f.hB) f.toll_le

def AnchorEnd (p : Panels) (r : History) :=
  r.start ∈ p.core.sites ∨ r.finish ∈ p.core.sites

lemma Fit.price_gap (f : p.Fit c C δ) (hi : p.input c X.1)
    (hr : r.Valid X.1 none) (h : p.Span j n r) (hw : p.AnchorEnd r) :
    c*|(r.displacement:ℝ)|/p.S.B (n*p.s) ≤ cost p.v r + p.toll*n := by
  have hg := hi.2.2.2 j n h.pos h.stop r hr h.left h.right hw
  have ht := (f.span n h.pos).2
  unfold toll
  linarith only [hg,mul_le_mul_of_nonneg_left ht (show 0 ≤ p.b.L by linarith [f.hL])]

lemma Fit.old_low (f : p.Fit c C δ) (hi : p.input c X.1)
    (hr : r.Valid X.1 none) (h : p.Span j n r) (hw : p.AnchorEnd r) :
    -(p.toll*n) ≤ cost p.v r := by
  have hb := (f.span n h.pos).1
  have h₁ := div_nonneg (mul_nonneg f.hc.le (abs_nonneg (r.displacement:ℝ))) hb.le
  linarith only [h₁,f.price_gap hi hr h hw]

lemma Fit.outside_low (f : p.Fit c C δ) (hi : p.input c X.1)
    (hr : r.Valid X.1 none) (h : p.Span j n r) (hw : p.AnchorEnd r)
    (ht : (n:ℝ)-1 ≤ t) : -p.toll ≤ cost p.v r+p.rate*t := by
  have h₁ : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast h.pos)
  have h₂ : p.toll ≤ p.rate := by unfold rate; linarith [f.toll_le,f.unit_pos]
  have h₃ : 0 ≤ p.rate := (show 0 ≤ p.toll from f.unit_nonneg).trans h₂
  linarith only [f.old_low hi hr h hw,mul_le_mul_of_nonneg_right h₂ h₁,
    mul_le_mul_of_nonneg_left ht h₃]

lemma Fine.few (f : p.Fine c C δ e H θ) (hi : p.input c X.1)
    (hr : r.Valid X.1 none) (h : p.Span j n r) (hw : p.AnchorEnd r)
    (ht : (n:ℝ)-2 ≤ t) (hc : cost p.v r + p.rate*t ≤ p.cap H) :
    (n:ℝ) ≤ θ*p.K ∧ cost p.v r + 2*(p.toll*n) ≤ p.cap H+2*p.rate := by
  have h₁ : 0 ≤ p.rate := by unfold rate; linarith [f.unit_pos]
  have h₂ := mul_le_mul_of_nonneg_left ht h₁
  have h₃ := mul_le_mul_of_nonneg_right f.toll_le (Nat.cast_nonneg (α := ℝ) n)
  have h₄ := mul_nonneg f.unit_pos.le (Nat.cast_nonneg (α := ℝ) n)
  have hs := f.save
  have hl := f.old_low hi hr h hw
  unfold rate at *
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 3*p.b.R₁*p.S.B p.s by linarith [f.unit_pos])
    linarith only [h₂,h₃,hl,hs,hc]
  · linarith only [h₂,h₃,h₄,hc]

lemma Fine.small_disp (f : p.Fine c C δ e H θ) (hi : p.input c X.1)
    (hr : r.Valid X.1 none) (h : p.Span j n r) (hw : p.AnchorEnd r)
    (hn : (n:ℝ) ≤ θ*p.K) (hc : cost p.v r + p.toll*n ≤ p.cap H+2*p.rate) :
    |(r.finish:ℝ)-r.start| ≤ e/4*p.S.W p.r := by
  have h₁ := (div_le_iff₀ (f.span n h.pos).1).mp ((f.price_gap hi hr h hw).trans hc)
  have h₂ := h₁.trans (f.disp n h.pos hn)
  rw [History.displacement,Int.cast_sub] at h₂
  apply le_of_mul_le_mul_left _ f.hc
  rwa [← mul_assoc]

end Panels

end TetrominoDeposition.Sh.Upright.Crossing

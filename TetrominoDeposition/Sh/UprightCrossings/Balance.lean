/-
Le Chen. T:sh-order, I13e–g. D2. Tracking the target from the one-panel inequalities.
Book, Chapter 20. Adapts Sh.AnchorCrossings.Balance.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Geometry

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree More Allowed)
namespace Panels

variable {p : Panels} {l : Datum} {c C δ : ℝ}

variable {u : ℕ → ℝ}

lemma Fit.rpos (f : p.Fit c C δ) : 0 ≤ p.b.R₁ := (sq_nonneg _).trans f.hR

lemma Fit.price (f : p.Fit c C δ) (i : Bool) : 0 ≤ p.b.R i ∧ 4*p.b.L ≤ p.b.H i := by
  have h₁ := f.hR
  have h₂ := f.hR'
  have h₃ := f.rpos
  have h₄ : 4*p.b.L ≤ (1+p.b.L)^2 := by nlinarith [sq_nonneg (1-p.b.L)]
  cases i <;> simp only [Budget.R,Budget.H,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> linarith

lemma Fit.target (f : p.Fit c C δ) (hl : p.Admits l) (j : ℕ) :
    3*p.b.R₁*p.S.B p.s ≤ p.aim l j - p.aim l (j+1) ∧
      p.aim l j - p.aim l (j+1) ≤ 5*p.b.R₁*p.S.B p.s := by
  have hr := f.hBr
  have hk : (0:ℝ) < p.K := Nat.cast_pos.mpr f.hK
  have he (n : ℕ) : p.aim l n =
      Lines.target (4*p.b.R₁*p.S.B p.s) (l.2.2*p.S.B p.r) p.K n := by
    unfold aim gain Lines.target
    field_simp
  rw [he,he]
  apply Lines.target_step f.hK
  rw [abs_mul,abs_of_pos hr]
  exact (mul_le_mul_of_nonneg_right hl.2.2.2 hr.le).trans f.offset

def Bounds (p : Panels) (l : Datum) (C : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ j < p.K,
    let i := p.selected l u j;
    -((p.b.R i+C*p.b.L)*p.S.B p.s) ≤ u (j+1)-u j ∧
      u (j+1)-u j ≤ -((p.b.H i-2*p.b.L)*p.S.B p.s)

lemma Fit.balance (f : p.Fit c C δ) (hl : p.Admits l) (h₀ : u 0 = 0)
    (h : p.Bounds l C u) : ∀ j ≤ p.K, |u j-p.aim l j| ≤ 3*p.b.R₂*p.S.B p.s := by
  have hb := f.hB.le
  have hL : 0 ≤ p.b.L := by linarith [f.hL]
  have hR := f.rpos
  have h₁ := f.hR'
  have h₂ := f.room
  have h₃ := mul_le_mul_of_nonneg_right f.hC hL
  apply Lines.track f.rpos f.hR' hb (by simp [aim,h₀]) (fun j _ => f.target hl j)
  · intro j hj he
    have hh := h j hj
    simp only [selected,not_lt.mpr he,decide_false,Budget.R,Budget.H,Bool.false_eq_true,
      ite_false] at hh
    constructor
    · exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hb)) hh.1
    · exact hh.2.trans (neg_nonpos.mpr (mul_nonneg (by nlinarith [sq_nonneg p.b.L]) hb))
  · intro j hj he
    have hh := h j hj
    simp only [selected,he,decide_true,Budget.R,Budget.H,ite_true] at hh
    constructor
    · exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hb)) hh.1
    · exact hh.2.trans (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hb))

end Panels

end TetrominoDeposition.Sh.Upright.Crossing

/-
Le Chen. T:sh-order, I13e–g. D3. One group, the time bound, and the lower bound for every
cheap path. Book, Chapter 20. Adapts Sh.AnchorCrossings.OneGroup.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Outside
public import TetrominoDeposition.Sh.UprightCrossings.Errors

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
variable {θ : ℝ} {u : Fin k → ℕ → ℝ} {U : p.Idx → Points} {X Y : Clock}
variable {n : ℕ} {q : ℕ → ℝ × Tag} {m : ℕ → ℕ} {r : History}
open Diameter (splice_before_lt_after splice_restrict)

variable (f : p.Fine c C δ e H θ) (w : p.Trace c δ z u U X Y r n q m)
include w f

lemma Trace.only_group (hc : cost p.v r ≤ (-p.gain+H)*p.S.B p.r) :
    p.One z e r q 0 n ∧ p.leftPay r q m ≤ p.cap H ∧ p.rightPay r q m n ≤ p.cap H := by
  have low (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) (h : p.One z e r q a b) :
      -p.allowance ≤ Charges.part r p.v p.rate q m a b := by
    obtain ⟨i,hi⟩ := h
    exact (f.coarse (w.lines.1 i) (w.ordered f hab hb) (w.panels _ hb).bound).trans
      (w.group_price f hab hb hi)
  have hsplit := Charges.part_split (v := p.v) (σ := p.rate) w.hits (cutting Y.1) w.valid m
  have hw : p.leftPay r q m + Charges.part r p.v p.rate q m 0 n +
      p.rightPay r q m n ≤ H*p.S.B p.r := by
    have hh := Charges.part_whole (v := p.v) (σ := p.rate) w.hits (cutting Y.1) w.valid m p.K
    rw [f.rate_gain] at hh
    unfold leftPay headGap rightPay tailGap
    linarith only [hc,hh]
  obtain ⟨h₁,h₂⟩ := w.outside f
  have hg := Lines.one_of_cheap f.room_cap.1 hsplit low (w.single f) (w.dear f)
    h₁ h₂ hw f.room_cap.2
  have hl := low 0 n (Nat.zero_le _) le_rfl hg
  have h₃ : 0 ≤ p.allowance :=
    mul_nonneg (show 0 ≤ p.D+1 by linarith [f.hD]) f.hBr.le
  have h₄ : 0 ≤ p.toll := f.unit_nonneg
  exact ⟨hg,by linarith only [hw,hl,h₂,h₃,h₄,f.room_cap.2],
    by linarith only [hw,hl,h₁,h₃,h₄,f.room_cap.2]⟩

lemma Trace.cheap (hc : cost p.v r ≤ (-p.gain+H)*p.S.B p.r) :
    time r.first ≤ p.a+e*p.r ∧ p.a+(p.d-e)*p.r ≤ time r.last ∧
    ∃ i, p.tube (z i) e r ∧ (-p.gain+(z i).2.2-e)*p.S.B p.r ≤ cost p.v r := by
  obtain ⟨⟨i,h⟩,h₁,h₂⟩ := w.only_group f hc
  obtain ⟨h₃,h₄,h₅⟩ := w.ends f h h₁ h₂
  have hd : θ ≤ e := by nlinarith [f.slope,f.hθ,f.hD]
  have hm := (w.panels n le_rfl).bound
  have htime := Lines.near_faces (K := p.K) (t := e*p.r) (a := p.a) (s := p.s)
    w.hits m (w.panels 0 (Nat.zero_le _)).right.le (w.panels n le_rfl).left.le
    (by
      have hx := f.duration (n := m 0+1) (by push_cast; exact h₃)
      push_cast at hx
      exact hx.trans (mul_le_mul_of_nonneg_right hd f.hr.le))
    (by
      have hx := f.duration (n := p.K-m n) (by rw [Nat.cast_sub hm.le]; exact h₄)
      rw [Nat.cast_sub hm.le] at hx
      exact hx.trans (mul_le_mul_of_nonneg_right hd f.hr.le))
  have ht : p.a+p.K*p.s = p.a+p.d*p.r := face_end f.hK
  refine ⟨htime.1,by linarith only [htime.2,ht],i,h₅,?_⟩
  have hprec := f.accurate (w.lines.1 i) (w.ordered f (Nat.zero_le _) le_rfl) hm h₃ h₄
  have hgrp := w.group_price f (Nat.zero_le _) le_rfl h
  obtain ⟨hl,hr⟩ := w.outside f
  have hh := Charges.part_whole (v := p.v) (σ := p.rate) w.hits (cutting Y.1) w.valid m p.K
  rw [f.rate_gain] at hh
  unfold leftPay headGap at hl
  unfold rightPay tailGap at hr
  linarith only [hprec,hgrp,hl,hr,hh]

end Panels

end TetrominoDeposition.Sh.Upright.Crossing

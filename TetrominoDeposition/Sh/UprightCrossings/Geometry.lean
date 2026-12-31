/-
Le Chen. T:sh-order, I13e–g. D2. Affine tube at all layers and the integer grid. Book,
Chapter 20. Adapts Sh.AnchorCrossings.Geometry.
-/
module

public import TetrominoDeposition.Sh.UprightCrossingsTarget
public import TetrominoDeposition.Shells.Lines.Grid
public import TetrominoDeposition.Shells.Lines.Boxes
public import TetrominoDeposition.Shells.Lines.Tracked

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

/-- Deterministic inequalities needed before choosing a line. -/
structure Fit (p : Panels) (c C δ : ℝ) : Prop where
  hd : 0 < p.d
  hr : 0 < p.r
  hK : 0 < p.K
  hD : 2 ≤ p.D
  hδ : δ ≤ 1
  hs : 0 < p.s
  hw : 1 ≤ p.w
  hWr : 0 < p.S.W p.r
  move : p.S.W p.r * (p.d / p.K) ≤ p.w
  hbox : 1 ≤ p.Dbox
  hL : 1 ≤ p.b.L
  fit : (p.b.L+p.Dbox+p.D+1)*p.w ≤ δ/10 * p.S.W p.r
  hB : 0 < p.S.B p.s
  hBr : 0 < p.S.B p.r
  span : ∀ n : ℕ, 1 ≤ n → p.S.B (n*p.s) ∈ Ioc 0 (n*p.S.B p.s)
  offset : p.D*p.S.B p.r ≤ p.b.R₁*p.S.B p.s*p.K
  hc : 0 < c
  hC : 5 ≤ C
  room : C*p.b.L ≤ p.b.R₁
  hR : (1+p.b.L)^2 ≤ p.b.R₁
  hR' : 20*p.b.R₁ ≤ p.b.R₂

def Admits (p : Panels) (l : Datum) : Prop :=
  |l.1| ≤ p.D ∧ |l.2.1| ≤ p.D ∧ |l.2.1-l.1| ≤ p.D*p.d ∧ |l.2.2| ≤ p.D

def scaled (p : Panels) (j : ℕ) := (j:ℝ) * p.d / p.K
def mid (p : Panels) (j : ℕ) := ((j:ℝ)+1/2) * p.d / p.K
def port (p : Panels) (l : Datum) (j : ℕ) := p.site l (p.scaled j)

lemma face_succ (p : Panels) (j : ℕ) : p.face (j+1) = p.face j + p.s := by
  unfold face; push_cast; ring

lemma face_mono (hs : 0 < p.s) : StrictMono p.face := by
  intro i j hij
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hs) _

lemma face_end (hk : 0 < p.K) : p.face p.K = p.a+p.d*p.r := by
  have h : (0:ℝ) < p.K := by exact_mod_cast hk
  unfold face s; field_simp

lemma Fit.scale (f : p.Fit c C δ) (j : ℕ) :
    (p.face j-p.a)/p.r = p.scaled j := by
  have hr := f.hr
  have hk : (0:ℝ) < p.K := Nat.cast_pos.mpr f.hK
  unfold face s scaled; field_simp; ring

lemma Fit.space (f : p.Fit c C δ) :
    0 < (p.spacing:ℝ) ∧ (p.spacing:ℝ) ≤ 2*p.w := by
  have h := f.hw
  unfold spacing
  exact ⟨by linarith [Int.le_ceil p.w],by linarith [Int.ceil_lt_add_one p.w]⟩

lemma Fit.round_error (f : p.Fit c C δ) (l : Datum) (j : ℕ) :
    |(p.x (p.nearest l j):ℝ)-p.z-p.S.W p.r*l.at p.d (p.mid j)| ≤ p.w := by
  obtain ⟨h,h'⟩ := f.space
  let x := p.S.W p.r*l.at p.d (p.mid j)
  have h₁ : |x/p.spacing-(p.nearest l j:ℝ)| ≤ 1/2 := abs_sub_round _
  have h₂ := mul_le_mul_of_nonneg_right h₁ h.le
  have h₃ : |x/p.spacing-(p.nearest l j:ℝ)| * |(p.spacing:ℝ)| ≤ p.w := by
    rw [abs_of_pos h]
    linarith
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ h.ne',abs_sub_comm] at h₃
  simp only [Panels.x,Int.cast_add,Int.cast_mul,add_sub_cancel_left]
  exact h₃

lemma Fit.grid (f : p.Fit c C δ) (hl : p.Admits l) {j : ℕ} (hj : j < p.K) :
    p.nearest l j ∈ p.grid := by
  have hd := f.hd
  have hk : (0:ℝ) < p.K := Nat.cast_pos.mpr f.hK
  have hj' : (j:ℝ)+1 ≤ p.K := by exact_mod_cast hj
  have hm : p.mid j ∈ Icc 0 p.d := by
    unfold mid
    exact ⟨by positivity,(div_le_iff₀ hk).mpr (by nlinarith)⟩
  have ha := mul_le_mul_of_nonneg_left (Lines.at_bound hd hl.1 hl.2.1 hm) f.hWr.le
  have hw : |p.S.W p.r*l.at p.d (p.mid j)| ≤ p.S.W p.r*p.D := by
    rw [abs_mul,abs_of_pos f.hWr]; exact ha
  have h₁ := f.round_error l j
  simp only [Panels.x,Int.cast_add,Int.cast_mul,add_sub_cancel_left] at h₁
  have ht := f.space.1
  have hh : |p.nearest l j| ≤ ⌊(p.D*p.S.W p.r+2*p.w)/p.spacing⌋ := by
    apply Int.le_floor.mpr
    rw [Int.cast_abs,le_div_iff₀ ht]
    rw [← abs_of_pos ht,← abs_mul]
    have h := f.hw
    have h₂ := abs_sub_le ((p.nearest l j:ℝ)*p.spacing)
      (p.S.W p.r*l.at p.d (p.mid j)) 0
    rw [sub_zero,sub_zero] at h₂
    linarith
  exact Finset.mem_Icc.mpr (abs_le.mp hh)

lemma Fit.near (f : p.Fit c C δ) (hl : p.Admits l) {j : ℕ} {u : ℝ}
    (hu : u ∈ Icc (p.scaled j) (p.scaled (j+1))) :
    |(p.x (p.nearest l j):ℝ)-p.z-p.S.W p.r*l.at p.d u| ≤ (p.D+1)*p.w := by
  have hd : 0 ≤ p.D := by linarith [f.hD]
  have hd' := f.hd
  have hk : (0:ℝ) < p.K := Nat.cast_pos.mpr f.hK
  have hu' : |p.mid j-u| ≤ p.d/p.K := by
    obtain ⟨h₁,h₂⟩ := hu
    unfold mid
    unfold scaled at h₁ h₂
    push_cast at h₂
    have h : 0 < p.d / p.K := by positivity
    rw [abs_le]
    rw [div_le_iff₀ hk] at h₁
    rw [le_div_iff₀ hk] at h₂
    constructor <;> field_simp <;> linarith
  have h := mul_le_mul_of_nonneg_left ((Lines.at_move f.hd hl.2.2.1 _ _).trans
    (mul_le_mul_of_nonneg_left hu' hd)) f.hWr.le
  have h' : |p.S.W p.r*l.at p.d (p.mid j) - p.S.W p.r*l.at p.d u| ≤ p.D*p.w := by
    rw [← mul_sub,abs_mul,abs_of_pos f.hWr]
    linarith only [h,mul_le_mul_of_nonneg_left f.move hd]
  linarith only [f.round_error l j,h',abs_sub_le ((p.x (p.nearest l j):ℝ)-p.z)
    (p.S.W p.r*l.at p.d (p.mid j)) (p.S.W p.r*l.at p.d u)]

end Panels

end TetrominoDeposition.Sh.Upright.Crossing

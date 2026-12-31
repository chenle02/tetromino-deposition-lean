/-
Le Chen. T:sh-order, I13e–g. D2. Confinement from either box or connection, with both
layers. Book, Chapter 20. Adapts Sh.AnchorCrossings.Tube.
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

lemma Fit.ends (f : p.Fit c C δ) (hl : p.Admits l) (j : ℕ) :
    p.port l j ∈ siteWindow (p.x (p.nearest l j)) ((2*p.D+4)*p.w) ∧
    p.port l (j+1) ∈ siteWindow (p.x (p.nearest l j)) ((2*p.D+4)*p.w) := by
  have h : p.scaled j ≤ p.scaled (j+1) := by
    rw [← f.scale,← f.scale]
    exact div_le_div_of_nonneg_right
      (sub_le_sub (face_mono f.hs (Nat.lt_succ_self j)).le le_rfl) f.hr.le
  suffices hh : ∀ u ∈ Icc (p.scaled j) (p.scaled (j+1)),
      p.site l u ∈ siteWindow (p.x (p.nearest l j)) ((2*p.D+4)*p.w) from
    ⟨hh _ ⟨le_rfl,h⟩,hh _ ⟨h,le_rfl⟩⟩
  intro u hu
  have hn := abs_le.mp (f.near hl hu)
  have hr := abs_le.mp (abs_sub_round (p.S.W p.r*l.at p.d u))
  change |(p.site l u:ℝ)-p.x (p.nearest l j)| ≤ _
  simp only [Strip.site,Int.cast_add]
  have hD : 0 ≤ p.D := by linarith [f.hD]
  have hw := f.hw
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hD (show 0 ≤ p.w by linarith)]

lemma Fit.tube (f : p.Fit c C δ) (hl : p.Admits l) {j : ℕ} {r : History}
    (ha : p.face j ≤ time r.first) (hb : time r.last ≤ p.face j+p.s)
    {w : ℝ} (hw : w ≤ (p.b.L+p.Dbox)*p.w)
    (ht : r.Confined none (siteWindow (p.x (p.nearest l j)) w)) :
    p.tube l (δ/10) r := by
  intro k hk
  have ht' : (time k-p.a)/p.r ∈ Icc (p.scaled j) (p.scaled (j+1)) := by
    rw [← f.scale,← f.scale,face_succ]
    exact ⟨div_le_div_of_nonneg_right
      (sub_le_sub (ha.trans (Interior.time_mono hk.2.1)) le_rfl) f.hr.le,
      div_le_div_of_nonneg_right
        (sub_le_sub ((Interior.time_mono hk.2.2).trans hb) le_rfl) f.hr.le⟩
  have hn := abs_le.mp (f.near hl ht')
  have hi := abs_le.mp (show |(r.site k:ℝ)-p.x (p.nearest l j)| ≤ w from ht k hk)
  have hw' := f.hWr
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ hw',sub_le_iff_le_add,div_le_iff₀ hw']
  constructor <;> linarith [f.fit]

lemma Fit.inside (f : p.Fit c C δ) (hl : p.Admits l) {k : Layer} {i : ℤ}
    (ha : p.a ≤ time k) (hb : time k ≤ p.a+p.d*p.r)
    (ht : |((i:ℝ)-p.z)/p.S.W p.r-l.at p.d ((time k-p.a)/p.r)| ≤ δ/10) :
    i ∈ p.core.sites := by
  have hu : (time k-p.a)/p.r ∈ Icc 0 p.d := by
    exact ⟨div_nonneg (sub_nonneg.mpr ha) f.hr.le,(div_le_iff₀ f.hr).mpr (by linarith)⟩
  have h₁ := abs_le.mp (Lines.at_bound f.hd hl.1 hl.2.1 hu)
  obtain ⟨h₂,h₃⟩ := abs_le.mp ht
  have hx : |((i:ℝ)-p.z)/p.S.W p.r| ≤ p.D+1 := by
    rw [abs_le]
    constructor <;> linarith [f.hδ]
  rw [abs_div,abs_of_pos f.hWr,div_le_iff₀ f.hWr] at hx
  exact hx

lemma Fit.kept (f : p.Fit c C δ) (hl : p.Admits l) {r : History}
    (h₁ : p.a ≤ time r.first) (h₂ : time r.last ≤ p.a+p.d*p.r)
    (ht : p.tube l (δ/10) r) : r.Confined none p.core.sites := by
  intro k hk
  exact f.inside hl (h₁.trans (Interior.time_mono hk.2.1))
    ((Interior.time_mono hk.2.2).trans h₂) (ht k hk)

lemma Fit.le_end (f : p.Fit c C δ) {j : ℕ} (hj : j ≤ p.K) :
    p.face j ≤ p.a+p.d*p.r :=
  ((face_mono f.hs).monotone hj).trans_eq (face_end f.hK)

lemma Fit.at_start (f : p.Fit c C δ) (l : Datum) :
    |((p.site l 0:ℝ)-p.z)/p.S.W p.r-l.at p.d 0| ≤ δ/10 := by
  have hn := abs_le.mp (abs_sub_round (p.S.W p.r*l.at p.d 0))
  have h := f.fit
  have hw := f.hw
  have h₁ : 0 ≤ p.w := by linarith
  have hg : 1 ≤ δ/10*p.S.W p.r := by
    linarith [mul_le_mul_of_nonneg_right f.hL h₁,mul_le_mul_of_nonneg_right f.hbox h₁,
      mul_le_mul_of_nonneg_right f.hD h₁]
  simp only [Strip.site,Int.cast_add,add_sub_cancel_left]
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ f.hWr,sub_le_iff_le_add,div_le_iff₀ f.hWr]
  constructor <;> linarith

end Panels

end TetrominoDeposition.Sh.Upright.Crossing

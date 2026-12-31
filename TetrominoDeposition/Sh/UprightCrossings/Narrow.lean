/-
Le Chen. T:sh-order, I13e–g. D3. A cheap ordinary gap stays close on both layers, from
either bounded end. Book, Chapter 20. Adapts Sh.AnchorCrossings.Narrow.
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
variable {θ : ℝ} {X : Clock} {j n : ℕ} {r : History} {t : ℝ}

def Pinned (p : Panels) (l : Datum) (e : ℝ) (r : History) : Prop :=
  p.Close l (e/4) (time r.first) r.start ∨ p.Close l (e/4) (time r.last) r.finish

lemma Fine.pin (f : p.Fine c C δ e H θ) (hl : p.Admits l)
    (hr : r.Valid X.1 none) (h : p.Span j n r) (hw : p.Pinned l e r) : p.AnchorEnd r := by
  obtain ⟨ha,hb⟩ := h.bounds f.toFit
  have hm := Interior.time_mono hr.2.2.1
  have he : e/4 ≤ δ/10 := by linarith [f.relax,f.he]
  exact hw.imp (fun h' => f.inside hl ha (hm.trans hb) (le_trans h' he))
    (fun h' => f.inside hl (ha.trans hm) hb (le_trans h' he))

lemma Fine.duration (f : p.Fine c C δ e H θ) (hn : (n:ℝ) ≤ θ*p.K) : n*p.s ≤ θ*p.r := by
  have h : 0 < (p.K:ℝ) := Nat.cast_pos.mpr f.hK
  have h₁ := mul_le_mul_of_nonneg_right hn f.hs.le
  have h₂ : θ*p.K*p.s ≤ θ*p.r := by
    unfold s
    rw [← mul_div_assoc,div_le_iff₀ h]
    nlinarith only [mul_le_mul_of_nonneg_left f.hd'
      (show 0 ≤ θ*p.r*p.K from mul_nonneg (mul_nonneg f.hθ.le f.hr.le) h.le)]
  exact h₁.trans h₂

lemma Fine.drift (f : p.Fine c C δ e H θ) (hl : p.Admits l) {a b : ℝ} {x y : ℤ}
    (ha : p.Close l (e/4) a x) (ht : |b-a| ≤ θ*p.r)
    (hx : |(y:ℝ)-x| ≤ e/4*p.S.W p.r) : p.Close l e b y := by
  have h₁ : |((y:ℝ)-p.z)/p.S.W p.r-((x:ℝ)-p.z)/p.S.W p.r| ≤ e/4 := by
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos f.hWr,div_le_iff₀ f.hWr]
    exact hx
  have h₂ : |(b-p.a)/p.r-(a-p.a)/p.r| ≤ θ := by
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos f.hr,div_le_iff₀ f.hr]; exact ht
  have h₃ := ((Lines.at_move f.hd hl.2.2.1 _ _).trans
    (mul_le_mul_of_nonneg_left h₂ (by linarith [f.hD]))).trans f.slope
  unfold Close at *
  obtain ⟨h₄,h₅⟩ := abs_le.mp ha
  obtain ⟨h₆,h₇⟩ := abs_le.mp h₁
  obtain ⟨h₈,h₉⟩ := abs_le.mp h₃
  rw [abs_le]
  constructor <;> linarith [f.he]

lemma Fine.narrow (f : p.Fine c C δ e H θ) (hl : p.Admits l) (hi : p.input c X.1)
    (hr : r.Valid X.1 none) (h : p.Span j n r) (hw : p.Pinned l e r)
    (ht : (n:ℝ)-2 ≤ t) (hc : cost p.v r + p.rate*t ≤ p.cap H) :
    (n:ℝ) ≤ θ*p.K ∧ p.tube l e r := by
  have hp := f.pin hl hr h hw
  obtain ⟨hn,hco⟩ := f.few hi hr h hp ht hc
  have htm : time r.last-time r.first ≤ θ*p.r := by
    have h₁ : p.face j ≤ time r.first := Interior.time_mono h.left
    have h₂ : time r.last ≤ p.face (j+n) := Interior.time_mono h.right
    unfold face at h₁ h₂
    push_cast at h₂
    linarith only [h₁,h₂,f.duration hn]
  have h₀ : 0 ≤ p.toll*n := mul_nonneg f.unit_nonneg (Nat.cast_nonneg _)
  have hd := f.small_disp hi hr h hp hn (by linarith only [h₀,hco])
  have hm := Interior.time_mono hr.2.2.1
  obtain ⟨ha,hb⟩ := h.bounds f.toFit
  have ends : r.start ∈ p.core.sites ∧ r.finish ∈ p.core.sites := by
    have h₁ : p.Close l e (time r.first) r.start ∧ p.Close l e (time r.last) r.finish := by
      rcases hw with hh|hh
      · exact ⟨le_trans hh (by linarith [f.he]),f.drift hl hh
          (by rw [abs_of_nonneg (sub_nonneg.mpr hm)]; exact htm) hd⟩
      · rw [abs_sub_comm] at hd
        exact ⟨f.drift hl hh (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hm)];
                                  exact htm) hd,le_trans hh (by linarith [f.he])⟩
    exact ⟨f.inside hl ha (hm.trans hb) (le_trans h₁.1 f.relax),
      f.inside hl (ha.trans hm) hb (le_trans h₁.2 f.relax)⟩
  refine ⟨hn,?_⟩
  intro a hq
  have cut := cutting X.1
  obtain ⟨hl₁,hx₁,hy₁⟩ := Diameter.splice_restrict cut hr hr.1 hq.1
    ⟨le_rfl,hq.2.1,hq.2.2⟩
  obtain ⟨hl₂,hx₂,hy₂⟩ := Diameter.splice_restrict cut hr hq.1 hr.2.1
    ⟨hq.2.1,hq.2.2,le_rfl⟩
  rw [site_initial hr] at hx₁
  have he₁ : p.AnchorEnd (r.restrict r.first a) := .inl (hx₁.symm ▸ ends.1)
  have he₂ : p.AnchorEnd (r.restrict a r.last) := .inr (hy₂.symm ▸ ends.2)
  have hs₁ := h.within le_rfl hq.2.2
  have hs₂ := h.within hq.2.1 le_rfl
  have he : cost p.v r = cost p.v (r.restrict r.first a)+cost p.v (r.restrict a r.last) := by
    simp only [cost,splice_pay_cut cut hr hq]
    dsimp only [History.duration,History.restrict]
    ring
  have hl' := Interior.time_mono hq.2.1
  have hr' := Interior.time_mono hq.2.2
  rcases hw with hw|hw
  · have hg := f.small_disp hi hl₁.1 hs₁ he₁ hn
      (by linarith only [he,hco,f.old_low hi hl₂.1 hs₂ he₂])
    rw [hy₁,hx₁] at hg
    exact f.drift hl hw (by rw [abs_of_nonneg (sub_nonneg.mpr hl')]; linarith) hg
  · have hg := f.small_disp hi hl₂.1 hs₂ he₂ hn
      (by linarith only [he,hco,f.old_low hi hl₁.1 hs₁ he₁])
    rw [hy₂,hx₂,abs_sub_comm] at hg
    exact f.drift hl hw (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hr')]; linarith) hg

end Panels

end TetrominoDeposition.Sh.Upright.Crossing

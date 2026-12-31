/-
Le Chen. T:sh-order, I13e–g. D3. The minimum must use an added launch. The initial site
identifies its line. Book, Chapter 20. Adapts Sh.AnchorCrossings.Winning.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Used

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

lemma Fine.winner (f : p.Fine c C δ e H θ) (hz : Allowed p.D δ p.d z)
    (hs : p.Samples U) (hi : p.input c X.1)
    (ha : Adds (p.bundle z u U) X Y) (hu : p.Run z u δ U X) (i : Fin k) :
    ∃ r : History, r.Across Y.1 none (before p.a) (before (p.a+p.d*p.r)) ∧
      r.start = p.site (z i) 0 ∧ r.finish = p.site (z i) p.d ∧
      p.tube (z i) e r ∧ cost p.v r ≤ (-p.gain+(z i).2.2+e)*p.S.B p.r := by
  obtain ⟨he,Z,hz',hm⟩ := hu i
  obtain ⟨r,hr,hx,hy,ht,hc⟩ := (hm p.K le_rfl).1
  have hk := (Nat.cast_pos (α := ℝ)).mpr f.hK
  rw [face_end f.hK] at hr
  rw [mul_comm (p.K:ℝ),mul_div_cancel_right₀ _ hk.ne'] at hy
  have hy' := (f.same hz hs ha hz' ht).mpr hr
  have hu' : 3*p.b.R₂*p.S.B p.s ≤ e*p.S.B p.r := by
    have h := f.small
    have h' := f.unit_nonneg
    unfold loss toll at h
    linarith only [h,h',mul_pos f.he f.hBr]
  have hu₁ := (abs_le.mp (he p.K le_rfl)).2
  rw [aim,mul_div_cancel_right₀ _ hk.ne',hc] at hu₁
  have upper : cost p.v r ≤ (-p.gain+(z i).2.2+e)*p.S.B p.r := by linarith only [hu₁,hu']
  have cheap : cost p.v r ≤ (-p.gain+H)*p.S.B p.r := by
    refine upper.trans (mul_le_mul_of_nonneg_right ?_ f.hBr.le)
    linarith [f.relax,f.hδ,f.hH,(abs_le.mp (hz.1 i).2.2.2).2]
  have hb : p.inStrip r := ⟨hr.2.1.ge,hr.2.2.le.trans (Diameter.splice_before_lt_after _).le⟩
  have h₁ := f.kept (hz.1 i) (r := r) (by rw [hr.2.1]; exact le_rfl)
    (by rw [hr.2.2]; exact le_rfl) ht
  have h₀ : r.On none r.first := ⟨hr.1.1,le_rfl,hr.1.2.2.1⟩
  have hw : r.start ∈ p.core.sites := by
    rw [← site_initial hr.1]; exact h₁ _ h₀
  obtain ⟨a,hh⟩ := f.forced hi ha hy' hw cheap
  obtain ⟨-,-,j,hj,-⟩ := f.used hz hs hi ha hu hy'.1 hb hh cheap
  have eq : i = j := f.separate hz (t := time r.first) (x := r.site r.first)
    (by rw [hr.2.1]; exact le_rfl)
    ((Interior.time_mono hr.1.2.2.1).trans (by rw [hr.2.2]; exact le_rfl))
    (ht _ h₀) ((hj _ h₀).trans f.relax)
  subst j
  exact ⟨r,hy',hx,hy,hj,upper⟩

theorem Fine.succeeds (f : p.Fine c C δ e H θ) (hz : Allowed p.D δ p.d z)
    (hs : p.Samples U) (hi : p.input c X.1)
    (ha : Adds (p.bundle z u U) X Y) (hu : p.Run z u δ U X) :
    p.succeeds z e p.gain H (p.bundle z u U) Y.1 := by
  refine ⟨f.winner hz hs hi ha hu,?_⟩
  rintro r hr hb ⟨a,h₁,h₂⟩ hc
  exact f.used hz hs hi ha hu hr hb (Lines.hit_of_uses hr h₁ h₂) hc

end Panels

end TetrominoDeposition.Sh.Upright.Crossing

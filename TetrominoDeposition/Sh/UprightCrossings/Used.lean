/-
Le Chen. T:sh-order, I13e–g. D3. The converse for any used launch, and necessity of a hit
on the full crossing. Book, Chapter 20. Adapts Sh.AnchorCrossings.Used.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.OneGroup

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

lemma Fine.used (f : p.Fine c C δ e H θ) (hz : Allowed p.D δ p.d z)
    (hs : p.Samples U) (hi : p.input c X.1)
    (ha : Adds (p.bundle z u U) X Y) (hu : p.Run z u δ U X)
    (hr : r.Valid Y.1 none) (hb : p.inStrip r)
    {a : ℝ × Tag} (hh : Lines.Hit (p.bundle z u U) r a)
    (hc : cost p.v r ≤ (-p.gain+H)*p.S.B p.r) :
    time r.first ≤ p.a+e*p.r ∧ p.a+(p.d-e)*p.r ≤ time r.last ∧
      ∃ i, p.tube (z i) e r ∧ (-p.gain+(z i).2.2-e)*p.S.B p.r ≤ cost p.v r := by
  obtain ⟨N,Q,h⟩ := (hs.total ha).listed hh
  have loc (i : ℕ) : ∃ j : ℕ, i ≤ N → p.InPanel j (Q i) := by
    by_cases h' : i ≤ N
    · obtain ⟨j,hj⟩ := hs.location f.hs (h.hit i h').1
      exact ⟨j,fun _ => hj⟩
    exact ⟨0,fun hh' => (h' hh').elim⟩
  choose M hM using loc
  have w : p.Trace c δ z u U X Y r N Q M := ⟨hz,hs,hi,ha,hu,hr,hb,h,hM⟩
  exact w.cheap f hc

lemma Fine.forced (f : p.Fine c C δ e H θ) (hi : p.input c X.1) {V : Points} (ha : Adds V X Y)
    (hr : r.Across Y.1 none (before p.a) (before (p.a+p.d*p.r)))
    (hx : r.start ∈ p.core.sites) (hc : cost p.v r ≤ (-p.gain+H)*p.S.B p.r) :
    ∃ a, Lines.Hit V r a := by
  by_contra! hn
  have hold : r.Across X.1 none (before p.a) (before (p.a+p.d*p.r)) := by
    apply Diameter.splice_persist hr
    intro t h₁ h₂ b
    rw [ha.2]
    exact or_iff_left (fun h => hn _ ⟨h,hr.2.1.trans_le h₁,h₂.trans_eq hr.2.2.symm,rfl⟩)
  have h : p.Span 0 p.K r := by
    refine ⟨f.hK,by omega,?_,?_⟩
    · rw [hr.2.1]; simp [face]
    · rw [hr.2.2,Nat.zero_add,face_end f.hK]; exact (splice_before_lt_after _).le
  have hc' : cost p.v r + p.rate*p.K ≤ p.cap H := by
    rw [f.rate_gain]
    unfold cap
    linarith [mul_le_mul_of_nonneg_right f.hD f.hBr.le,f.hBr]
  have hk := (f.few hi hold.1 h (.inl hx) (t := p.K) (by linarith) hc').1
  have hp : 0 < (p.K:ℝ) := Nat.cast_pos.mpr f.hK
  exact (mul_lt_of_lt_one_left hp (show θ < 1 by linarith [f.short])).not_ge hk

end Panels

end TetrominoDeposition.Sh.Upright.Crossing

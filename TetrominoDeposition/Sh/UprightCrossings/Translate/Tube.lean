/-
Le Chen. T:sh-order, I13e–g. D3. Position and time are invariant after subtracting the
origin. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Translate.History
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Shells
open Cell (AxisZ Tag)
open Shells.Variables (Scales)
open Shells.Diameter (Region)
open Shells.Lines (Clock Datum Adds Agree Change Coupled Allowed)

open Insertion

namespace Strip

open Interior PanelShift

variable {q : Strip} {l : Datum} {p : History} {e : ℝ}

lemma tube_away (h : q.home.tube l e p) : q.tube l e (q.away p) := by
  intro c hc
  have hm : p.On none (slide (-q.a) c) :=
    ⟨Trace.Meet.slide_layer _ hc.1,lower_pull (r := q.a) hc.2.1,
      upper_pull (r := q.a) hc.2.2⟩
  have h₁ := h _ hm
  have hs : (q.away p).site c = p.site (slide (-q.a) c) + q.z := by
    rw [away,shift_site,← carry_site q.a p (slide (-q.a) c),slide_undo,sub_neg_eq_add]
  rw [hs,Int.cast_add,add_sub_cancel_right]
  change |((p.site _ : ℝ) - (↑(0:ℤ):ℝ))/q.S.W q.r -
    l.at q.d ((time c + -q.a - 0)/q.r)| ≤ e at h₁
  simpa only [Int.cast_zero,sub_zero,← sub_eq_add_neg] using h₁

lemma tube_back (h : q.home.tube l e (q.back p)) : q.tube l e p := by
  intro c hc
  have hm : (q.back p).On none (slide (-q.a) c) :=
    Trace.Meet.translate_on _ (show (shiftPath q.z p).On none c from hc)
  have hh := h _ hm
  rw [back,carry_site,shift_site] at hh
  change |((↑(p.site c - q.z) : ℝ) - (↑(0:ℤ):ℝ))/q.S.W q.r -
    l.at q.d ((time c + -q.a - 0)/q.r)| ≤ e at hh
  simpa only [Int.cast_sub,Int.cast_zero,sub_zero,← sub_eq_add_neg] using hh

lemma inStrip_back (h : q.inStrip p) : q.home.inStrip (q.back p) := by
  have h₁ : slide (-q.a) (before q.a) ≤ (q.back p).first := slide_le.mpr h.1
  have h₂ : (q.back p).last ≤ slide (-q.a) (after (q.a+q.d*q.r)) := slide_le.mpr h.2
  rw [slide_before,add_neg_cancel] at h₁
  rw [slide_after,show q.a+q.d*q.r + -q.a = 0+q.d*q.r by ring] at h₂
  exact ⟨h₁,h₂⟩

lemma site_away (q : Strip) (l : Datum) (t : ℝ) :
    q.home.site l t + q.z = q.site l t := by
  simp only [site,home,zero_add,add_comm q.z]

end Strip

end TetrominoDeposition.Sh.Upright.Crossing

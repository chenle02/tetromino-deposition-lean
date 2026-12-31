/-
Le Chen. T:sh-order, I13e–g. D1. Move arbitrary closed subintervals to the one-sided
comparison. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Slab.Shape
public import TetrominoDeposition.Sh.UprightAddition.Slide
public import TetrominoDeposition.Shells.Intervals.Extend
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

open Graphical Addition PanelShift

namespace Slab

variable {S : Scales} {g : ℝ → ℝ} {q l C a T y u : ℝ}
  {k : ℕ} {X Y : AxisZ} {n : Counts}

lemma cost_carry (r v : ℝ) (p : History) : cost v (carry r p) = cost v p := by
  rw [cost,cost,carry_duration,Trace.Meet.translate_pay]

lemma endpoints_carry {c d : Layer} {i j : ℤ} {p : History} {b r : ℝ}
    (he : ∀ t, a ≤ t → t ≤ b → ∀ z, Launch X t z ↔ Launch Y (t+r) z)
    (hc : a ≤ time c) (hd : time d ≤ b) (hp : Endpoints X none c d i j p) :
    Endpoints Y none (slide r c) (slide r d) i j (carry r p) := by
  obtain ⟨⟨hv,hs,hf⟩,hi,hj⟩ := hp
  have h₁ := (Intervals.before_le hc).trans_eq hs.symm
  have h₂ := hf.trans_le (Intervals.le_after hd)
  exact ⟨⟨translate_segment he hv h₁ h₂,congrArg (slide r) hs,congrArg (slide r) hf⟩,
    hi,(finish_carry _ _).trans hj⟩

lemma compare (he : ∀ t, a ≤ t → t ≤ a+T → ∀ z,
      Launch X t z ↔ Launch (Anchor.axis n) (t + -(a+T)) z)
    (hb : CostComparison S g q l (1/8) C k 0 T y u n) :
    Parts.Comparison S (g 0) (shape g q l) q C k a T y u X := by
  intro c d hc hd hs ht hcd i j h x A
  let b := a+T
  have hc' : -T ≤ time (slide (-b) c) := by change -T ≤ time c + -b; unfold b; linarith
  have hd' : time (slide (-b) d) ≤ 0 := by change time d + -b ≤ 0; unfold b; linarith
  have hcd' : time (slide (-b) c) < time (slide (-b) d) := add_lt_add_left hcd _
  have hit : inside 0 T (slide (-b) c) (slide (-b) d) := by
    refine ⟨⟨Trace.Meet.slide_layer _ hc,Trace.Meet.slide_layer _ hd,
      Prod.Lex.toLex_le_toLex.mpr (.inl hcd'),?_⟩,?_,?_⟩
    · simpa [Anchor.post] using Intervals.le_after hd'
    · simpa using hc'
    · simpa using hd'
  have heq : time (slide (-b) d) - time (slide (-b) c) = h := by
    change time d + -b - (time c + -b) = time d - time c
    ring
  have hh := hb _ _ hit hcd' i j
  dsimp only at hh
  rw [heq] at hh
  constructor
  · intro p hp
    have hm := endpoints_carry he hs ht hp
    have hl := hh.1 _ hm.1 hm.2.1 hm.2.2
    rwa [cost_carry] at hl
  · intro hx hA
    obtain ⟨p,hp,hi,hj,hv⟩ := hh.2 hx hA
    have hr : ∀ t, -T ≤ t → t ≤ 0 → ∀ z,
        Launch (Anchor.axis n) t z ↔ Launch X (t+b) z := by
      intro t ht hu z
      have h₁ : a ≤ t+b := by unfold b; linarith
      have h₂ : t+b ≤ a+T := by unfold b; linarith
      have h₃ := he _ h₁ h₂ z
      rw [show t + b + -(a+T) = t by unfold b; ring] at h₃
      exact h₃.symm
    have hm := endpoints_carry (i := i) (j := j) (p := p) hr hc' hd' ⟨hp,hi,hj⟩
    rw [slide_undo,slide_undo] at hm
    refine ⟨_,hm,?_⟩
    rw [cost_carry,shape_cone (show 0 < h from sub_pos.mpr hcd) hx,← mul_assoc]
    exact hv

end Slab

end TetrominoDeposition.Sh.Upright.Crossing

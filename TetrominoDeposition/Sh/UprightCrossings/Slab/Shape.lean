/-
Le Chen. T:sh-order, I13e–g. D1. A common comparison coefficient in a smaller cone. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.AnalyticBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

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

variable {S : Scales} {g : ℝ → ℝ} {q l C h d : ℝ} {k : ℕ}

lemma shape_cone (hh : 0 < h) (hd : |d| ≤ q*h) :
    shape g q l h d = h * Dual.phi g (d/h) := by
  have hd' : |d/h| ≤ q := by
    rw [abs_div,abs_of_pos hh]
    exact (div_le_iff₀ hh).mpr hd
  rw [shape,ite_eq_right hh.ne',continued,ite_eq_left hd']

lemma analytic_of_support (phys : S.Physical g) (hs : SupportBounds S g)
    (hc : cone g q l) (hC : 1 ≤ C) (hk : 1 ≤ k) :
    Nonempty (Analytic S g (shape g q l) q C k) := by
  obtain ⟨B,w,m,hB,hw,hm,go⟩ := hs
  obtain ⟨_,hn,hd,_,ht⟩ := go _ _ hc
  let δ := min q w / (2*B)
  have hp := lt_min hc.1 hw
  have hB' := zero_lt_one.trans hB
  have hd₀ : 0 < δ := div_pos hp (by positivity)
  have hd₁ : B*δ < min q w := by
    unfold δ
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith only [mul_pos hB' hp]
  have hd₂ : δ ≤ q :=
    (le_mul_of_one_le_left hd₀.le hB.le).trans (hd₁.le.trans (min_le_left _ _))
  obtain ⟨c,M,hc₀,_,bounds⟩ := (ht δ (by positivity) hd₁).2
  let F := max 1 (max c⁻¹ M)
  have hF : 1 ≤ F := le_max_left _ _
  have hFc : c⁻¹ ≤ F := (le_max_left _ _).trans (le_max_right _ _)
  have hFM : M ≤ F := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨phys,hC,hk,fun h x hh => (hn h x hh.le).2,
    fun h t x hh ht => hd h t x hh.le ht,F,δ,m,hF,⟨hd₀,hd₂⟩,hm,?_⟩⟩
  filter_upwards [bounds,eventually_gt_atTop 0] with t h ht x
  have hb := phys.pos t ht
  have hw : 0 < S.W t := pow_pos hb 2
  constructor
  · intro hx
    refine le_trans ?_ ((h x).1 hx)
    calc
      _ ≤ S.B t * (|x| / S.W t) / c⁻¹ :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hFc
      _ = _ := by rw [div_inv_eq_mul]; ring
  · intro hx
    rw [shape_cone ht (hx.trans (mul_le_mul_of_nonneg_right hd₂ ht.le))]
    exact ((h x).2 hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hFM hb.le) (by positivity))

end TetrominoDeposition.Sh.Upright.Crossing

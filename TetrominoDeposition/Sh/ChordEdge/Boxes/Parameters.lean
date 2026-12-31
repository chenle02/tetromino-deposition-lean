/-
Le Chen. P:sh-chord B1. Fix the clipping, exponential and tilt parameters before the horizon.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Lists
public import TetrominoDeposition.Sh.ChordEdge.Boxes.Deviation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

structure Settings (D C ρ σ b ξ : ℝ) where
  H : ℝ
  κ : ℝ
  γ : ℝ
  L : ℝ
  H_pos : 0 < H
  H_ge : b ≤ H
  H_high : cost D * H⁻¹ ≤ ξ/8
  rate : κ = ξ^2 / (8 * H^2)
  rate_pos : 0 < κ
  rate_le : κ ≤ 1
  gamma_pos : 0 < γ
  few : γ * Real.log (16/κ) ≤ κ/4
  tilt : 1 < L
  track : 24 * (C+3) ≤ ρ * γ * L
  slow : 2*H/σ * (C+3) / L ≤ ξ/8

lemma settings (D C b σ : ℝ) {ρ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ) :
    Nonempty (Settings D C ρ σ b ξ) := by
  let H := max b (max ξ (cost D / (ξ/8)))
  have hH : b ≤ H := le_max_left _ _
  have hx : ξ ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hp := hξ.trans_le hx
  have ht : cost D * H⁻¹ ≤ ξ/8 := by
    have hh : cost D / (ξ/8) ≤ H := (le_max_right _ _).trans (le_max_right _ _)
    rw [← div_eq_mul_inv,div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hh
  let κ := ξ^2 / (8 * H^2)
  have hk : 0 < κ := by unfold κ; positivity
  have hu : κ ≤ 1 := by
    rw [show κ = ξ^2 / (8 * H^2) from rfl,div_le_one (by positivity)]
    nlinarith
  obtain ⟨γ,hg,he⟩ := entropy hk hu
  let A := 24 * (C+3) / (ρ*γ)
  let B := (2*H/σ * (C+3)) / (ξ/8)
  let L := max 2 (max A B)
  have hL : 1 < L := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ha : A ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hb : B ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨H,κ,γ,L,hp,hH,ht,rfl,hk,hu,hg,he,hL,?_,?_⟩
  · rw [mul_comm _ L]
    exact (div_le_iff₀ (by positivity)).mp ha
  · rw [div_le_iff₀ (zero_lt_one.trans hL),mul_comm _ L]
    exact (div_le_iff₀ (by positivity)).mp hb

end TetrominoDeposition.Sh.ChordEdge.Boxes

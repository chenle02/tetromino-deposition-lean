/-
Le Chen. Proof. The lower moment is `Cell.fixedVariance`; the exponential moment comes
from the first flat tail of `FixedTailBounds` at age s = t.
-/
module

public import TetrominoDeposition.Shells.SelectedInputs.ExpTail
public import TetrominoDeposition.Cell.FixedVarianceClosure
public import TetrominoDeposition.Cell.FixedTailsTransfer

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Shells.SelectedInputs

open Graphical (Counts Time)
open Variables (Scales)

universe u

/-- The lower power ratio makes the scale diverge. -/
lemma tendsto_scale {S : Scales} {v : ℝ → ℝ} (h : S.Physical v) :
    Tendsto S.B atTop atTop := by
  have ht0 : 0 < S.t₀ := lt_of_lt_of_le zero_lt_one h.t₀_ge
  have hB0 : 0 < S.B S.t₀ := h.pos S.t₀ ht0
  have hR : 0 < S.R := lt_of_lt_of_le zero_lt_one h.R_ge
  have key : ∀ t, S.t₀ ≤ t → S.B S.t₀ / S.R * (t / S.t₀) ^ S.a ≤ S.B t := by
    intro t ht
    have h1 := (le_div_iff₀ hB0).mp (h.ratios S.t₀ t le_rfl ht).1
    calc S.B S.t₀ / S.R * (t / S.t₀) ^ S.a = (t / S.t₀) ^ S.a / S.R * S.B S.t₀ := by ring
      _ ≤ S.B t := h1
  have hlim : Tendsto (fun t : ℝ => S.B S.t₀ / S.R * (t / S.t₀) ^ S.a) atTop atTop :=
    ((tendsto_rpow_atTop h.a_pos).comp (tendsto_id.atTop_div_const ht0)).const_mul_atTop
      (div_pos hB0 hR)
  exact tendsto_atTop_mono' atTop ((eventually_ge_atTop S.t₀).mono key) hlim

theorem physicalFixed : PhysicalFixed.{u} := by
  intro α hα v S hv hS hFT hTP Ω _ P _ N B hM w X
  have hw : w = v := hv Ω P N B hM
  obtain ⟨c, C, t₀, hc, -, -, hvar⟩ :=
    Cell.fixedVariance α v S.B hα (tendsto_scale hS) hFT.1 hTP
  obtain ⟨hmom, -⟩ := hvar Ω P N B hM
  obtain ⟨t₁, C₁, c₁, -, hc₁, htl⟩ := hFT.2
  obtain ⟨-, htail, -⟩ := htl Ω P N B hM
  refine ⟨c, max 1 (max C₁ 1 * Real.exp (c₁/2) / (1 - Real.exp (-(c₁/2)))), c₁/2, hc,
    le_max_left _ _, half_pos hc₁, ?_⟩
  filter_upwards [eventually_ge_atTop (max t₀ (max t₁ 1))] with t ht
  have ht0 : t₀ ≤ t := (le_max_left _ _).trans ht
  have ht1 : t₁ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have hpos : 0 < t :=
    lt_of_lt_of_le zero_lt_one (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
  have hcast : ((t.toNNReal : Time) : ℝ) = t := Real.coe_toNNReal t hpos.le
  have hBpos : 0 < S.B t := hS.pos t hpos
  obtain ⟨hint, hlow, -, -⟩ := hmom t.toNNReal (by rw [hcast]; exact ht0) 0
  rw [hcast] at hlow
  refine ⟨hint, hlow, ?_⟩
  have hY : AEMeasurable (fun ω => |X t ω - w 0 * t| / S.B t) P :=
    (continuous_abs.measurable.comp_aemeasurable
      (hint.aemeasurable.sub_const (w 0 * t))).div_const _
  have htl' : ∀ z : ℝ, 1 ≤ z →
      P.real {ω | z < |X t ω - w 0 * t| / S.B t} ≤ C₁ * Real.exp (-(c₁*z)) := by
    intro z hz
    have h := htail t.toNNReal (by rw [hcast]; exact ht1) t.toNNReal le_rfl 0 z hz
    have hset : {ω | z < |X t ω - w 0 * t| / S.B t} =
        {ω | z * S.B ((t.toNNReal : Time) : ℝ) <
          |Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 0 t.toNNReal ω -
            ((t.toNNReal : Time) : ℝ) * v 0|} := by
      ext ω
      show z < |X t ω - w 0 * t| / S.B t ↔ z * S.B ((t.toNNReal : Time) : ℝ) <
        |Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 0 t.toNNReal ω -
          ((t.toNNReal : Time) : ℝ) * v 0|
      rw [hcast, lt_div_iff₀ hBpos, hw, mul_comm (v 0) t]
      rfl
    rw [hset]
    exact (Cell.FixedTails.point_tail hM _ _).trans h
  obtain ⟨hi, hb⟩ := exp_of_tail hY hc₁ htl'
  have e : (fun ω => Real.exp (c₁/2 * |X t ω - w 0 * t| / S.B t)) =
      fun ω => Real.exp (c₁/2 * (|X t ω - w 0 * t| / S.B t)) := by
    funext ω
    rw [mul_div_assoc]
  rw [e]
  exact ⟨hi, hb.trans (le_max_right _ _)⟩

end TetrominoDeposition.Shells.SelectedInputs

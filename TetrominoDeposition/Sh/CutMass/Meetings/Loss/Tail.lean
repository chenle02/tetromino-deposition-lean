/- Le Chen. V.1. Two tails for a maximum, adapting Sh.Duration.site_second. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.BinLossTarget
public import TetrominoDeposition.Sh.CutMass.Meetings.Loss.Reader
public import TetrominoDeposition.Sh.Duration.Flat
public import TetrominoDeposition.Shells.SelectedInputs.ExpTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Loss

open Graphical Shells Anchor
open Shells.Variables (Scales)
open ProbabilityTheory
open scoped NNReal
open Sh.SlabCost (cost)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {v C c t₀ : ℝ} {b : ℝ → ℝ}

def bound (C c : ℝ) := max (2*C) 1 * Real.exp (c/2) / (1 - Real.exp (-(c/2)))

lemma bound_pos (C : ℝ) (hc : 0 < c) : 0 < bound C c := by
  have he : Real.exp (-(c/2)) < 1 :=
    (Real.exp_lt_exp.mpr (by linarith : -(c/2) < 0)).trans_eq Real.exp_zero
  exact div_pos (mul_pos (zero_lt_one.trans_le (le_max_right _ _)) (Real.exp_pos _))
    (sub_pos.mpr he)

lemma height_meas (hn : Clocks P N) (t : Time) (i : ℤ) (n : ℕ) :
    AEMeasurable (height N t i n) P :=
  ((readBin_meas t i n).comp hn.1).aemeasurable.congr (read_ae hn t i n)

omit [MeasurableSpace Ω] in
lemma height_zero (N : Ω → Counts) (t : Time) (i : ℤ) :
    height N t i 0 = anchorScore N t 0 i := by
  funext ω
  obtain ⟨j,hj,he⟩ := peak_is_max i 0 (fun k => anchorScore N t 0 k ω)
  have hj0 : j = 0 := by rw [Finset.mem_Icc] at hj; omega
  simpa only [height,hj0,add_zero] using he

lemma peak_exp (hn : Clocks P N) (htail : AnchorInverseTails P N v b C c t₀)
    (hc : 0 < c) (t : Time) (ht : t₀ ≤ (t:ℝ)) (hb : 0 < b t)
    (i : ℤ) {R : ℝ} (hR : 0 ≤ R) (hB : R ≤ b t ^ 2) :
    let X := height N t i ⌊R⌋₊
    Integrable (fun ω => Real.exp (c/2 * |X ω - v*t| / b t)) P ∧
      (∫ ω, Real.exp (c/2 * |X ω - v*t| / b t) ∂P) ≤ bound C c := by
  intro X
  let Y := fun ω => |X ω - v*t| / b t
  have hY : AEMeasurable Y P := by
    have hm : Measurable (fun x : ℝ => |x-v*t| / b t) := by fun_prop
    exact hm.comp_aemeasurable (height_meas hn t i ⌊R⌋₊)
  suffices H : ∀ z : ℝ, 1 ≤ z → P.real {ω | z < Y ω} ≤ 2*C * Real.exp (-(c*z)) by
    simpa only [Y, ← mul_div_assoc, bound] using SelectedInputs.exp_of_tail hY hc H
  intro z hz
  obtain ⟨hu,hl⟩ := htail t ht t le_rfl z hz
  let J := {j : ℤ | |(j:ℝ)-i| ≤ R}
  have hd : ∀ j ∈ J, ∀ k ∈ J, |(j:ℝ)-k| ≤ 2 * b t ^ 2 := by
    intro j hj k hk
    change |(j:ℝ)-i| ≤ R at hj
    change |(k:ℝ)-i| ≤ R at hk
    obtain ⟨h₁,h₂⟩ := abs_le.mp hj
    obtain ⟨h₃,h₄⟩ := abs_le.mp hk
    rw [abs_le]
    constructor <;> linarith
  let U := {ω | inverseExcess (N ω) t J v (b t) z}
  let L := {ω | z * b t < (t:ℝ)*v - run 1 (N ω) full 0 0 t i}
  refine le_trans (b := P.real (U ∪ L)) ?_ ((measureReal_union_le _ _).trans
    ((add_le_add (hu J hd).2 (hl i).2).trans_eq (by ring)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [Cell.search_event hn] with ω hw
  intro he
  change z < |X ω - v*t| / b t at he
  rcases lt_abs.mp ((lt_div_iff₀ hb).mp he) with he | he
  · left
    obtain ⟨j,hj,hmax⟩ := peak_is_max i ⌊R⌋₊ (fun k => anchorScore N t 0 k ω)
    have hj' : i+j ∈ J := by simpa [J] using (in_bin hR).mp hj
    obtain ⟨x,hx⟩ := Duration.run_attained hw.1 t (i+j)
    refine ⟨0,bot_le,i+j,hj',x,_,hx,?_⟩
    simp only [NNReal.coe_zero,sub_zero,Duration.run_eq_score hw.1]
    apply lt_of_lt_of_le _ (le_add_of_nonneg_right (by positivity))
    change X ω = anchorScore N t 0 (i+j) ω at hmax
    rw [hmax,mul_comm v] at he
    exact he
  · right
    have h : anchorScore N t 0 i ω ≤ X ω := peak_center i ⌊R⌋₊ (fun k => anchorScore N t 0 k ω)
    change z * b t < (t:ℝ)*v - run 1 (N ω) full 0 0 t i
    rw [Duration.run_eq_score hw.1]
    change z * b t < (t:ℝ)*v - anchorScore N t 0 i ω
    linarith

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Loss

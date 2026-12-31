/-
Le Chen. I10i V.1. Book, Chapter 20. Adapts Shells.Selected.DeficitBlocks for upright
payments.
-/
module

public import TetrominoDeposition.Sh.UprightExposure.Spatial
public import TetrominoDeposition.Shells.Selected.Deficit

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace

open Shells
open Shells.Variables (Scales)
open Cell (AxisZ)
open Diameter (slab)

open Graphical (Counts Clocks Time)

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma field_exp (h : Clocks P N) (t : Time) (a : ℝ) :
    Integrable (fun ω => Real.exp (a * field N t 0 0 ω)) P := by
  have hi := physicalInputs Ω P N h bar (.inr rfl)
  refine (Cell.score_exp_int hi .output 0 0 t (a/4)).congr ?_
  filter_upwards [four h t 0] with w hw
  change Real.exp (a / 4 * Cell.scoreFromZero N (fun _ => M) .output 0 0 t w) = _
  rw [hw]
  congr 1
  ring

lemma field_mgf (h : Clocks P N) (t : Time) (a : ℝ) :
    mgf (field N t 0 0) P a =
      mgf (Cell.scoreFromZero N (fun _ => M) .output 0 0 t) P (a/4) := by
  apply integral_congr_ae
  filter_upwards [four h t 0] with w hw
  rw [hw]
  congr 1
  ring

lemma field_blocks (h : Clocks P N) (t : Time) (y : ℝ) (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    mgf (fun ω => field N t 0 0 ω - y) P a ^ m ≤
      mgf (fun ω => field N (m*t) 0 0 ω - m*y) P a := by
  let F := Cell.batch .output 0 t m 0 ∘ Cell.sampleScores N (fun _ => M)
  have hi := physicalInputs Ω P N h bar (.inr rfl)
  have hp := Cell.block_law hi .output 0 t m 0
  have hx := Cell.fromZero_int hi .output 0 0 t
  have he : mgf (∑ i, Cell.samples F i) P (a/4) = mgf (field N t 0 0) P a ^ m := by
    rw [field_mgf h]
    exact Cell.sample_mgf hx.aemeasurable hp (a/4)
  have hl : (∑ i, Cell.samples F i) ≤ᵐ[P] Cell.scoreFromZero N (fun _ => M) .output 0 0 (m*t) := by
    filter_upwards [Cell.search_event h] with ω hw
    rw [Finset.sum_apply]
    exact Cell.gain_sum hw.1 hw.2 M t .output 0 m 0
  have hg : mgf (field N t 0 0) P a ^ m ≤ mgf (field N (m*t) 0 0) P a := by
    rw [← he,field_mgf h]
    exact mgf_mono_of_nonneg hl (by positivity) (Cell.score_exp_int hi .output 0 0 _ _)
  simp only [sub_eq_add_neg,mgf_add_const,mul_pow]
  rw [← Real.exp_natCast_mul,show (m:ℝ)*(a * -y) = a * -(m*y) by ring]
  exact mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le

end TetrominoDeposition.Sh.Upright.Trace

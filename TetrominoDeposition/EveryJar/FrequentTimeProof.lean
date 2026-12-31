/-
Le Chen. T:line-variance (c), probability conclusion of L:jar-time.
The grid may accept extra paths. Intersect each grid event with the actual
bad-path event before taking the limit. This gives the needed equivalence
on regular records without selecting a measurable witness.
-/
module

public import TetrominoDeposition.EveryJar.FrequentTimeProofCover
public import TetrominoDeposition.EveryJar.FrequentTimeProofEstimate
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.EveryJar

open Graphical Cell FrequentGrid

/-- Uniform over all joint mark laws and all realizations, with the terminal
fixed before the probability is taken. No estimate of weighted rewards is used. -/
theorem shortFrequentTime_le {μ : Measure Mark} [IsProbabilityMeasure μ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Marks} (h : Inputs μ P N B) (t : Time) (y : ℤ) :
    P.real (shortFrequentTime μ N B t y) ≤ 96 * Real.exp (-(t : ℝ) / 4) := by
  let E := shortFrequentTime μ N B t y
  let G (m : ℕ) := grid μ (mesh 0 t m) m y false ((t : ℝ) / 384)
  let test (m : ℕ) : Set Ω :=
    if (mesh 0 t m : ℝ) ≤ 1 / 1000 then E ∩ recordOf N B ⁻¹' G m else ∅
  have hm (m : ℕ) : MeasurableSet (test m) := by
    unfold test
    split
    · exact (shortFrequentTime_measurable μ h.1.1 h.2.1 t y).inter
        (record_meas h (grid_meas _ _ _ _ _ _))
    · exact MeasurableSet.empty
  have hb (m : ℕ) (hm' : 0 < m) : P.real (test m) ≤ 96 * Real.exp (-(t : ℝ) / 4) := by
    unfold test
    split
    · rename_i hd
      have hu := FrequentGrid.grid_bound h (mesh 0 t m) hd m y false ((t : ℝ) / 384)
      rw [tick_end (show 0 ≤ t from bot_le) hm', bound, show factor false = 96 from rfl,
        show 96 * ((t : ℝ) / 384) - t / 2 = -(t : ℝ) / 4 by ring] at hu
      exact (measureReal_mono inter_subset_right (measure_ne_top P _)).trans hu
    · rw [measureReal_empty]
      exact mul_nonneg (by norm_num) (Real.exp_pos _).le
  have hsmall : ∀ᶠ m in atTop, (mesh 0 t m : ℝ) ≤ 1 / 1000 := by
    have hl := (mesh_small 0 t).eventually
      (gt_mem_nhds (show (0 : Time) < 1 / 1000 by norm_num))
    filter_upwards [hl] with m hm'
    simpa using NNReal.coe_le_coe.mpr hm'.le
  refine (limit_bound E test _ hm hb ?_).2
  filter_upwards [regular_ae h.1] with ω hω
  constructor
  · rintro ⟨l, hp, ha⟩
    filter_upwards [hsmall, eventually_grid μ hω hp ha] with m hd hg
    rw [show test m = _ from ite_eq_left hd]
    exact ⟨⟨l, hp, ha⟩, hg⟩
  · intro he
    obtain ⟨m, hd, hm'⟩ := (hsmall.and he).exists
    unfold test at hm'
    rw [ite_eq_left hd] at hm'
    exact hm'.1

theorem jarTimeBound.{u} : JarTimeBound.{u} := by
  refine ⟨jarPathCodes, 96, by norm_num, ?_⟩
  intro μ _ Ω _ P _ N B h t y
  exact ⟨shortFrequentTime_measurable μ h.1.1 h.2.1 t y, shortFrequentTime_le h t y⟩

end TetrominoDeposition.EveryJar

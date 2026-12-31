/-
Le Chen. Drift from a uniform error in the mean and the launch-count speed. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.Endpoint

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped Topology

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {π : Measure (Surface L)} [IsProbabilityMeasure π]

def peakDrift (μ : Measure Mark) [IsProbabilityMeasure μ] (π : Measure (Surface L)) :=
  ∫ p, delta 0 p ∂π.prod (streamLaw L μ)

lemma mean_error (ha : Admissible L μ) (hp : 0 < interactionMass μ)
    (hs : Stationary μ π) (n : ℕ) :
    |expectedHeight L μ n - n * peakDrift μ π| ≤ 1 + 8 * rangeBound L μ := by
  let Q := π.prod (streamLaw L μ)
  let D := flatSite (L := L) n - peakSum n
  have hf := (flatSite_l2 ha π n).integrable one_le_two
  have hg : MemLp (peakSum n) 2 Q := sum_columns_l2 (delta_l2 ha π) n
  have hs' := (flatSite_l2 ha π n).sub hg
  have e : (∫ p, flatSite n p ∂Q) = expectedHeight L μ n := by
    have hm := (height_columns ha (stream_iid L μ) n 0).aestronglyMeasurable
    exact (measurePreserving_snd.hasLaw.integral_comp hm).trans
      (column_expectation ha (stream_iid L μ) n 0)
  unfold peakDrift
  rw [← e,← peakSum_mean ha hs,← integral_sub hf (hg.integrable one_le_two)]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (hs'.integrable one_le_two).abs
    ((integrable_const (1:ℝ)).add hs'.integrable_sq) ?_).trans ?_
  · intro p
    change |D p| ≤ 1 + D p ^ 2
    nlinarith [sq_nonneg (|D p| - 1),sq_abs (D p)]
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hs'.integrable_sq,integral_const,probReal_univ,one_smul]
    exact add_le_add_right (endpoint_mean_square ha hp hs n) _

lemma drift_eq (ha : Admissible L μ) (hp : 0 < interactionMass μ)
    (hs : Stationary μ π) : peakDrift μ π = launchSpeed L μ := by
  let a := fun n : ℕ => expectedHeight L μ n / n
  have h := stream_iid L μ
  have hc : Tendsto a atTop (𝓝 (launchSpeed L μ)) := by
    have he := mean_of_l1 (Y := fun n z => height (id z) n 0 / n)
      (fun n => (prefix_integrable h n (fun f => f 0)).div_const _) (count_l1 ha h 0)
    simpa only [integral_div,column_expectation ha h] using he
  let C := 1 + 8 * rangeBound L μ
  have hd : Tendsto a atTop (𝓝 (peakDrift μ π)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop C)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hpos : (0:ℝ) < n := by exact_mod_cast hn
    rw [Real.dist_eq]
    dsimp only [a]
    rw [div_sub' hpos.ne',abs_div,abs_of_pos hpos]
    simpa only [mul_comm (peakDrift μ π)] using
      div_le_div_of_nonneg_right (mean_error ha hp hs n) hpos.le
  exact tendsto_nhds_unique hd hc

end TetrominoDeposition.Ring

/-
Le Chen. Control of the change of the first absolute deviation. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreSupplyClock

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages.ScoreSupply

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {p s t a u D z : ℝ}

lemma change_bound (X : Diagram Ω) (u : ℝ) (hst : s ≤ t) :
    |X.fluct t u - X.fluct s u| ≤ 2 * X.d * (avg X t u - avg X s u) := by
  have hm : ∀ᵐ ω ∂X.law, raw X s u ω ≤ raw X t u ω := by
    filter_upwards [search_event X.clocks.1] with ω hw
    exact score_time_mono hw.1 hw.2 (marks (X.B ω)) .output 0 (u/X.d)
      (show X.physical s ≤ X.physical t from
        Real.toNNReal_mono (div_le_div_of_nonneg_right hst X.pos.le))
  have ha : avg X s u ≤ avg X t u := integral_mono_ae (raw_int X s u) (raw_int X t u) hm
  let f := fun p ω => |X.score 0 p u 0 ω - X.mean p u|
  have hi (p : ℝ) : Integrable (f p) X.law :=
    ((score_int X p u).sub (integrable_const _)).abs
  have hj : Integrable (fun ω => raw X t u ω - raw X s u ω) X.law := (raw_int X t u).sub (raw_int X s u)
  have hk := integrable_const (μ := X.law) (avg X t u - avg X s u)
  change |(∫ ω, f t ω ∂X.law) - (∫ ω, f s ω ∂X.law)| ≤ _
  rw [← integral_sub (hi t) (hi s)]
  refine (abs_integral_le_integral_abs ..).trans ?_
  calc
    _ ≤ ∫ ω, X.d * ((raw X t u ω - raw X s u ω) +
        (avg X t u - avg X s u)) ∂X.law := by
      refine integral_mono_ae ((hi t).sub (hi s)).abs ((hj.add hk).const_mul _) ?_
      filter_upwards [hm] with ω hw
      simp only [f, centered]
      refine (abs_abs_sub_abs_le _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_of_pos X.d_pos, sub_sub_sub_comm]
      apply mul_le_mul_of_nonneg_left _ X.d_pos.le
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sub_nonneg.mpr hw),
        abs_of_nonneg (sub_nonneg.mpr ha)])
    _ = _ := by
      rw [integral_const_mul, integral_add hj hk, integral_sub (raw_int X t u)
        (raw_int X s u), integral_const]
      simp only [probReal_univ, one_smul, avg]
      ring

lemma duration_bound (X : Diagram Ω) (hu : |u / X.d| ≤ D) (hs : 0 ≤ s) (hst : s ≤ t) :
    |X.fluct t u - X.fluct s u| ≤ 2 * gainBound X.α D / X.d * (t-s) := by
  have he : avg X t u - avg X s u ≤ gainBound X.α D * (t / (X.α:ℝ) - s / (X.α:ℝ)) :=
    site_duration X.clocks X.pos hu 0 (div_nonneg hs X.pos.le)
      (div_le_div_of_nonneg_right hst X.pos.le)
  have hd := X.d_pos
  refine (change_bound X u hst).trans ((mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ 2 * X.d)).trans_eq ?_)
  rw [← show X.d^2 = (X.α:ℝ) from Real.sq_sqrt X.pos.le]
  field_simp

end TetrominoDeposition.Ages.ScoreSupply

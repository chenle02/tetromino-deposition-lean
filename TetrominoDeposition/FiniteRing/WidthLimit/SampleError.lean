/- Le Chen. T:width-limit. Replacing the entries of a finite sample. Book, Chapter 6. -/
module

public import TetrominoDeposition.FiniteRing.WidthLimit.Average

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory Function Set
open scoped Topology

namespace TetrominoDeposition.FiniteRing.Limit

open Graphical LineVariance TetrominoDeposition.Ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type} [Fintype ι] [Nonempty ι]

lemma replace_sample {X Y : ι → Ω → ℝ} (hx : ∀ i, MemLp (X i) 2 P)
    (hy : ∀ i, MemLp (Y i) 2 P) {a : ℝ} (ha : ∀ i, mse P (fun ω => X i ω - Y i ω) 0 ≤ a)
    (c : ℝ) :
    mse P (fun ω => sample (fun i => X i ω)) c ≤
      2 * (a + mse P (fun ω => sample (fun i => Y i ω)) c) := by
  have he : (fun ω => sample (fun i => X i ω) - sample (fun i => Y i ω)) =
      fun ω => sample (fun i => X i ω - Y i ω) := by
    funext ω
    simp only [sample, Finset.sum_sub_distrib, sub_div]
  refine (mse_pair (sample_mem X hx) (sample_mem Y hy) c).trans ?_
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left ((mse_sample (fun i ω => X i ω - Y i ω)
      (fun i => (hx i).sub (hy i)) 0).trans (sample_bound _ _ ha)) _) (by norm_num)

lemma bias_sq {X Y : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    ((∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P)^2 ≤ mse P (fun ω => X ω - Y ω) 0 := by
  have hv := variance_nonneg (X - Y) P
  rw [variance_eq_sub (hx.sub hy)] at hv
  change 0 ≤ (∫ ω, (X ω - Y ω)^2 ∂P) - (∫ ω, X ω - Y ω ∂P)^2 at hv
  rw [integral_sub (hx.integrable one_le_two) (hy.integrable one_le_two)] at hv
  simpa only [mse,sub_zero] using sub_nonneg.mp hv

end TetrominoDeposition.FiniteRing.Limit

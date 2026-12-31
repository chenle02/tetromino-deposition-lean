/-
Le Chen. Standard deviations and variance rates under a bounded L² error. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.SpreadClosure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.Ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

private lemma sqrt_integral_sq_norm (hx : MemLp X 2 P) :
    Real.sqrt (∫ ω, X ω ^ 2 ∂P) = ‖hx.toLp X‖ := by
  have he : (∫ ω, X ω ^ 2 ∂P) = ‖hx.toLp X‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hx.coeFn_toLp] with ω hω
    rw [Real.inner_apply, hω, sq]
  rw [he, Real.sqrt_sq (norm_nonneg _)]

variable [IsProbabilityMeasure P]

/-- Apply the reverse triangle inequality to the centered variables. -/
lemma variance_distance (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    |Real.sqrt (variance X P) - Real.sqrt (variance Y P)| ≤
      Real.sqrt (∫ ω, (X ω - Y ω)^2 ∂P) := by
  let U (ω : Ω) := X ω - ∫ a, X a ∂P
  let V (ω : Ω) := Y ω - ∫ a, Y a ∂P
  have hu : MemLp U 2 P := hx.sub (memLp_const (∫ a, X a ∂P))
  have hv : MemLp V 2 P := hy.sub (memLp_const (∫ a, Y a ∂P))
  have he : (∫ ω, (U - V) ω ^ 2 ∂P) = variance (X - Y) P := by
    rw [variance_eq_integral (hx.sub hy).aemeasurable]
    refine integral_congr_ae ?_
    filter_upwards with ω
    rw [integral_sub' (hx.integrable one_le_two) (hy.integrable one_le_two)]
    simp only [Pi.sub_apply, U, V]
    ring
  have hd := abs_norm_sub_norm_le (hu.toLp U) (hv.toLp V)
  rw [← MemLp.toLp_sub hu hv, ← sqrt_integral_sq_norm hu, ← sqrt_integral_sq_norm hv,
    ← sqrt_integral_sq_norm (hu.sub hv), he] at hd
  rw [variance_eq_integral hx.aemeasurable, variance_eq_integral hy.aemeasurable]
  refine hd.trans (Real.sqrt_le_sqrt ?_)
  simpa only [Pi.pow_apply, Pi.sub_apply] using
    variance_le_expectation_sq (hx.sub hy).aestronglyMeasurable

/-- A uniform second moment bound on the difference preserves the variance
rate for every normalization tending to infinity. -/
lemma variance_transfer {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l atTop)
    {F G : ι → Ω → ℝ} {v B : ℝ}
    (hb : ∀ i, (∫ ω, (F i ω - G i ω)^2 ∂P) ≤ B)
    (hF : ∀ i, MemLp (F i) 2 P) (hG : ∀ i, MemLp (G i) 2 P)
    (hlim : Tendsto (fun i => variance (G i) P / r i) l (𝓝 v)) (hv : 0 ≤ v) :
    Tendsto (fun i => variance (F i) P / r i) l (𝓝 v) := by
  have hzero : Tendsto (fun i => Real.sqrt B / Real.sqrt (r i)) l (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hr).const_div_atTop _
  have hroot : Tendsto (fun i => Real.sqrt (variance (F i) P / r i)) l (𝓝 (Real.sqrt v)) := by
    refine hlim.sqrt.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hzero)
    rw [dist_comm, Real.dist_eq, Real.sqrt_div (variance_nonneg (F i) P),
      Real.sqrt_div (variance_nonneg (G i) P), ← sub_div, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg (r i))]
    exact div_le_div_of_nonneg_right
      ((variance_distance (hF i) (hG i)).trans (Real.sqrt_le_sqrt (hb i)))
      (Real.sqrt_nonneg _)
  have hs := hroot.pow 2
  rw [Real.sq_sqrt hv] at hs
  refine hs.congr' ?_
  filter_upwards [hr.eventually (eventually_ge_atTop (0 : ℝ))] with i hi
  exact Real.sq_sqrt (div_nonneg (variance_nonneg _ _) hi)

end TetrominoDeposition.Ring

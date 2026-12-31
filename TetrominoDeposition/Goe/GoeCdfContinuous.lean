/-
Le Chen. The distribution function F₁ is continuous. On bounded sets of s the kernel Ai(a + b
+ s) on the half line has one integrable exponential bound in a, so the Fredholm series
converges along every convergent sequence. The bound for Ai and the convergence of the series
are ported from airy1-gumbel-lean 3ede111e.
-/
module

public import TetrominoDeposition.Goe.LawTarget
import TetrominoDeposition.Goe.FlatSeriesProof
import TetrominoDeposition.Goe.Airy1GumbelContrib.Airy.AiryIdentity
import TetrominoDeposition.Goe.Airy1GumbelContrib.FddMeasure.FredholmSeries
import Mathlib.MeasureTheory.Integral.ExpDecay

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Goe

private lemma airyAi_continuous : Continuous airyAi := by
  have h : airyAi = airyAiReal := funext fun x => (airyAiReal_eq x).symm
  rw [h]
  exact continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyAiReal x).continuousAt

/-- On each half line [-B, ∞) the Airy function has an exponential bound. -/
private lemma airyAi_bound (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, -B ≤ u → ‖airyAi u‖ ≤ C * Real.exp (-(2 / 3) * u) := by
  obtain ⟨C, hC⟩ := airyAiReal_le
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -B) (b := 1)).exists_bound_of_continuousOn
    airyAi_continuous.continuousOn
  refine ⟨max |C| (|M| * Real.exp (2 / 3)), le_max_of_le_left (abs_nonneg _), fun u hu => ?_⟩
  rcases le_total u 1 with h | h
  · calc ‖airyAi u‖ ≤ |M| := (hM u ⟨hu, h⟩).trans (le_abs_self _)
      _ = |M| * Real.exp (2 / 3) * Real.exp (-(2 / 3)) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ max |C| (|M| * Real.exp (2 / 3)) * Real.exp (-(2 / 3) * u) := by
          refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 (by linarith))
            (Real.exp_pos _).le (le_max_of_le_left (abs_nonneg _))
  · have p0 : 0 < airyAi u := airyAiReal_eq u ▸ airyAiReal_pos_of_nonneg (by linarith)
    have p1 : u ^ (-1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
    have p2 : u ≤ u ^ (3 / 2 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have p3 : 0 ≤ u ^ (-1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg p0.le]
    calc airyAi u ≤ C * u ^ (-1 / 4 : ℝ) * Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) :=
          airyAiReal_eq u ▸ hC u h
      _ ≤ |C| * 1 * Real.exp (-(2 / 3) * u) := by
          refine mul_le_mul (mul_le_mul (le_abs_self _) p1 p3 (abs_nonneg _))
            (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
      _ ≤ _ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

private lemma goeCdf_eq (s : ℝ) :
    goeCdf s = AiryFdd.kernelFredholmSeries (volume.restrict (Ioi (0 : ℝ)))
      fun a b => airyAi (a + b + s) := by
  unfold goeCdf AiryFdd.kernelFredholmSeries AiryFdd.kernelFredholmCoeff airyMinors
  refine tsum_congr fun n => ?_
  rw [← mul_assoc, mul_one_div]
  rfl

/-- **F₁ is continuous.** -/
public theorem continuous_goeCdf : Continuous goeCdf := by
  refine continuous_iff_seqContinuous.2 fun u s hu => ?_
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto u hu).exists_norm_le
  have hB' (m : ℕ) : |u m| ≤ B := hB _ (mem_range_self m)
  obtain ⟨C, hC0, hC⟩ := airyAi_bound B
  let g : ℝ → ℝ := fun a => C * Real.exp (2 / 3 * B) * Real.exp (-(2 / 3) * a)
  -- off the half line the kernels are set to zero, so that the bound holds everywhere
  let K : ℝ → ℝ → ℝ → ℝ := fun s a b => if 0 < a ∧ 0 < b then airyAi (a + b + s) else 0
  have hK (s : ℝ) : goeCdf s =
      AiryFdd.kernelFredholmSeries (volume.restrict (Ioi (0 : ℝ))) (K s) := by
    rw [goeCdf_eq]
    unfold AiryFdd.kernelFredholmSeries AiryFdd.kernelFredholmCoeff
    refine tsum_congr fun n => ?_
    congr 2
    refine integral_congr_ae ?_
    have hpos : ∀ᵐ p : Fin n → ℝ ∂(Measure.pi fun _ => volume.restrict (Ioi (0 : ℝ))),
        ∀ i, 0 < p i :=
      ae_all_iff.2 fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually
        (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hpos] with p hp
    simp [K, hp]
  have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have key := AiryFdd.tendsto_kernelFredholmSeries_of_row_bound
    (μ := volume.restrict (Ioi (0 : ℝ))) (K := K s) (Kₙ := fun m => K (u m)) (g := g)
    (fun m => Measurable.ite hset (airyAi_continuous.measurable.comp
      ((measurable_fst.add measurable_snd).add_const _)) measurable_const)
    ((integrableOn_exp_mul_Ioi (by norm_num : (-(2 / 3) : ℝ) < 0) 0).const_mul _)
    (fun a => by positivity)
    (fun m a b => ?_)
    (fun n => Eventually.of_forall fun p i j => ?_)
  · simpa only [Function.comp_def, hK] using key
  · by_cases h : 0 < a ∧ 0 < b
    · have h1 := abs_le.1 (hB' m)
      simp only [K, h, and_self, ite_true, g]
      refine (hC _ (by linarith [h.1, h.2])).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [h.2])) hC0
    · simp only [K, h, ite_false, norm_zero, g]
      positivity
  · by_cases h : 0 < p i ∧ 0 < p j
    · simp only [K, h, and_self, ite_true]
      exact (airyAi_continuous.tendsto _).comp (tendsto_const_nhds.add hu)
    · simp only [K, h, ite_false]
      exact tendsto_const_nhds

end TetrominoDeposition.Goe

/-
Le Chen. Bounds for eventual tests under a time-average limit. Book, Chapter 15
(E:fixed-rough).
-/
module

public import TetrominoDeposition.Cell.StationaryMomentsTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace StationaryMoments

open scoped Topology

/-- A fixed initial interval contributes at most a constant divided by T. -/
lemma average_le {f : ℝ → ℝ} {T : ℕ → ℝ} {M c b : ℝ}
    (hT : ∀ n, 0 < T n) (ht : Tendsto T atTop atTop)
    (hi : ∀ n, IntegrableOn f (Icc 0 (T n)))
    (hl : Tendsto (fun n => (∫ t in Icc 0 (T n), f t) / T n) atTop (𝓝 b))
    (hb : ∀ t, f t ≤ M) (hc : ∀ᶠ t in atTop, f t ≤ c) : b ≤ c := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp hc
  let S := Icc 0 U
  let k := volume.real S * (M - c)
  have hk : Tendsto (fun n => k / T n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hu : Tendsto (fun n => c + k / T n) atTop (𝓝 c) := by
    simpa only [add_zero] using hk.const_add c
  refine le_of_tendsto_of_tendsto hl hu ?_
  filter_upwards [ht.eventually (eventually_ge_atTop U)] with n hn
  let μ := volume.restrict (Icc 0 (T n))
  let g := S.indicator (fun _ => M - c)
  have hg : Integrable g μ := (integrable_const _).indicator measurableSet_Icc
  have hfg : ∀ᵐ t ∂μ, f t ≤ c + g t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
    by_cases hs : t ∈ S
    · rw [show g t = M - c from indicator_of_mem hs _]
      linarith [hb t]
    · rw [show g t = 0 from indicator_of_notMem hs _, add_zero]
      exact hU t (le_of_not_gt fun h' => hs ⟨h.1, h'.le⟩)
  have h := integral_mono_ae (hi n) ((integrable_const c).add hg) hfg
  have hg' : (∫ t, g t ∂μ) = k := by
    unfold g μ
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right
      (Icc_subset_Icc_right hn), setIntegral_const, smul_eq_mul]
  have hμ : μ.real univ = T n := by
    rw [show μ.real univ = volume.real (Icc 0 (T n)) by simp [μ, measureReal_def],
      Real.volume_real_Icc_of_le (hT n).le, sub_zero]
  change (∫ t, f t ∂μ) ≤ ∫ t, c + g t ∂μ at h
  rw [integral_add (integrable_const c) hg, integral_const, hμ, smul_eq_mul, hg'] at h
  refine (div_le_div_of_nonneg_right h (hT n).le).trans_eq ?_
  rw [add_div, mul_comm (T n), mul_div_cancel_right₀ _ (hT n).ne']

end StationaryMoments

end TetrominoDeposition.Cell

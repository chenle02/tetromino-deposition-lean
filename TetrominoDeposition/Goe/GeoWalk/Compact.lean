/- Le Chen. Internal walk lemma of T8. Weak convergence in the compact-open
topology. The path criterion is Scaling.tendsto_paths from the stationary profile. -/
module

public import TetrominoDeposition.Goe.GeoWalk.Steady

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace TetrominoDeposition.Goe.Geo.Tilt
open Scaling

variable {S : Type} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q] {B : S → ℝ → ℝ}

lemma curve_values (hb : LineBrownian Q 2 B) (p : ℝ) (J : Finset ℝ) :
    TendstoInDistribution (fun n ω => curveValues J (curve n ω)) atTop
      (fun s => J.restrict (motion B p s)) (fun _ => law p) Q := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (values_limit hb p J) ?_ ?_
  · refine tendstoInMeasure_iff_norm.mpr fun ε hε => ENNReal.tendsto_nhds_zero.mpr fun η hη => ?_
    let k := ⌈∑ x ∈ J, |x|⌉₊ + 1
    have hk (j : J) : |(j : ℝ)| < k := by
      have h := Finset.single_le_sum (f := fun x : ℝ => |x|)
        (fun x _ => abs_nonneg x) j.property
      unfold k
      push_cast
      linarith [Nat.le_ceil (∑ x ∈ J, |x|)]
    obtain ⟨d,hd,h⟩ := steady p k (ε/2) (half_pos hε) η hη
    have close (j : J) : ∀ᶠ n in atTop,
        site n 0 (index n j) ∈ Icc (-(k:ℝ)) k ∧ |(j:ℝ) - site n 0 (index n j)| ≤ d := by
      have hlim : Tendsto (fun n => site n 0 (index n j)) atTop (𝓝 (j:ℝ)) := by
        simpa [site,width] using index_limit j
      exact (hlim.eventually (Icc_mem_nhds (abs_lt.mp (hk j)).1 (abs_lt.mp (hk j)).2)).and
        ((hlim.const_sub j.val).abs.eventually (ge_mem_nhds (by simpa using hd)))
    filter_upwards [h, eventually_all.mpr close, eventually_gt_atTop 0] with n hn hj hpos
    refine le_trans (measure_mono ?_) hn
    intro ω hω hgood
    simp only [mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero] at hω
    apply not_lt_of_ge hω
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos hε).le).2 fun j => ?_)
      (half_lt_self hε)
    simp only [Pi.sub_apply, Finset.restrict, curveValues,
      Real.norm_eq_abs, sampled, ← curve_site hpos]
    exact hgood _ (abs_le.mp (hk j).le) _ (hj j).1 (hj j).2
  · intro n
    exact ((show Continuous (curveValues J) from continuous_pi fun _ =>
      continuous_eval_const _).measurable.comp (curve_meas n)).aemeasurable

omit [IsProbabilityMeasure Q] in
def driftPath (hb : LineBrownian Q 2 B) (p : ℝ) (s : S) : C(ℝ,ℝ) :=
  ⟨motion B p s, (hb.continuous s).add (continuous_const.mul continuous_id)⟩

omit [IsProbabilityMeasure Q] in
lemma drift_meas (hb : LineBrownian Q 2 B) (p : ℝ) : Measurable (driftPath hb p) :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    ((measurable_pi_apply x).comp hb.measurable).add_const (p*x)

/-- Convergence in law on compact windows, with no coupling assumption. -/
theorem compact_walk (hb : LineBrownian Q 2 B) (p : ℝ) :
    TendstoInDistribution curve atTop (driftPath hb p) (fun _ => law p) Q := by
  let β := Q.map (driftPath hb p)
  have hm := drift_meas hb p
  have hβ : IsProbabilityMeasure β := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    inferInstance
  let X := fun r : ℝ => curve ⌊r⌋₊
  have tr : TendstoInDistribution X atTop id (fun _ => law p) β := by
    refine tendsto_paths (fun _ => curve_meas _) ?_ ?_
    · intro J U hu
      have mv : Measurable (curveValues J) :=
        (show Continuous (curveValues J) from continuous_pi fun _ => continuous_eval_const _).measurable
      have h := (curve_values hb p J).tendsto.comp
        (tendsto_nat_floor_atTop (α := ℝ))
      have t := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hu
      have e1 : Q.map (fun s => J.restrict (motion B p s)) U = β (curveValues J ⁻¹' U) := by
        rw [show (fun s => J.restrict (motion B p s)) = curveValues J ∘ driftPath hb p from rfl,
          ← Measure.map_map mv hm, Measure.map_apply mv hu.measurableSet]
      have e2 (r : ℝ) :
          (law p).map (fun ω => curveValues J (curve ⌊r⌋₊ ω)) U =
            law p {ω | curveValues J (X r ω) ∈ U} :=
        Measure.map_apply (mv.comp (curve_meas _)) hu.measurableSet
      rw [← e1]
      exact le_trans t (le_of_eq (congrArg (liminf · atTop) (funext e2)))
    · intro k e he η hη
      obtain ⟨d,hd,h⟩ := steady p k e he η hη
      exact ⟨d,hd,tendsto_nat_floor_atTop.eventually h⟩
  refine ⟨fun n => (curve_meas n).aemeasurable, hm.aemeasurable, ?_⟩
  have ht := tr.tendsto.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, X, Nat.floor_natCast, Measure.map_id, β] using ht

end TetrominoDeposition.Goe.Geo.Tilt

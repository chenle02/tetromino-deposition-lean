/- Le Chen. Project to the level at zero and use the second moment to
pass from convergence in distribution to convergence of expectations. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Finite
public import TetrominoDeposition.Goe.GeoBrownian.Continuum
public import TetrominoDeposition.Goe.VarianceMoments

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace TetrominoDeposition.Goe.Geo.Tilt

theorem mean_dyadic (hmax : RowMaximum) (strip : LatticeStrip) (hs : LimitStrip) :
    LimitMeanDyadic := by
  intro T Ω _ _ μ _ w φ P _ k hw hl h p hd hh hh' S _ Q _ B hb
  let J : Finset ℝ := {0}
  let F := fun v : Vector J => v.2 ⟨0,by simp [J]⟩
  have hc : Continuous F := by unfold F; fun_prop
  have t := (finite strip continuumCut hw hl (hs _ _ _ _ _ _ _ hw hl)
    hd hh hh' hb p false J).continuous_comp hc
  let X := fun m (q : T × Sample) => obs w (scale (φ m)) (levels h (φ m)) false q 0
  let Y := fun q : Ω × S => forward (k h q.1) (fun x => B q.2 x + p*x) 0
  have e (n : ℕ) : index n 0 = 0 := by simp [index]
  have g : TendstoInDistribution X atTop Y (fun _ => μ.prod (law p)) (P.prod Q) := by
    simp only [Function.comp_def,F,samplePair,limitPairAt,e] at t
    exact t
  obtain ⟨M,b⟩ := moment strip hw p
  have bd : ∀ᶠ m in atTop, MemLp (X m) 2 (μ.prod (law p)) ∧
      (∫ q, X m q ^ 2 ∂μ.prod (law p)) ≤ M := by
    filter_upwards [(scale_top hl.mono).eventually b,regular hl.mono hd hh hh'] with m bm hm
    exact bm _ hm.1 hm.2.1 hm.2.2
  obtain ⟨mem,lim⟩ := VarianceMoments.mean_limit g bd
  refine ⟨mem.integrable (by norm_num),tendsto_nhds_unique lim ?_⟩
  refine (limit_mean hw p hd hl.mono).congr' (Eventually.of_forall fun m => ?_)
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  unfold X obs
  rw [best_output hmax (show 0 < scale (φ m) by unfold scale; positivity),zero_add]

end TetrominoDeposition.Goe.Geo.Tilt

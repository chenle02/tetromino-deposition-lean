/- Le Chen. Pass the finite-dimensional joint identity to the limit. The weak uniqueness
argument adapts ReferenceJointProof. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Finite
public import TetrominoDeposition.Goe.GeoBrownian.Join
public import TetrominoDeposition.Goe.GeoBrownian.Continuum

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace TetrominoDeposition.Goe.Geo.Tilt

variable {Ω S T : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure Ω} {Q : Measure S} {μ : Measure T}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure μ]
  {w : T → Weights} {φ : ℕ → ℕ}
  {k : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ} {h : ℝ}
  {J : Finset ℝ}

def recover (hj : 0 ∈ J) (v : Vector J) : Vector J :=
  ((fun y => v.2 ⟨0,hj⟩ - v.2 y), fun y => v.1 y + v.2 ⟨0,hj⟩)

lemma recover_cont (hj : 0 ∈ J) : Continuous (recover hj) := by unfold recover; fun_prop

lemma recover_exact (hw : FairWeights μ w) (hmax : RowMaximum)
    (hj : 0 ∈ J) (h : ℝ) (m : ℕ) :
    IdentDistrib (samplePair J w h false m) (recover hj ∘ samplePair J w h true m)
      (μ.prod (law 0)) (μ.prod (law 0)) := by
  let F := fun q : Row × Row =>
    ((fun x : J => q.1 (index (scale m) x)), fun x : J => q.2 (index (scale m) x))
  have hf : Measurable F := by unfold F; fun_prop
  have hn : 0 < scale m := by unfold scale; positivity
  have a := (lattice_pair hw 0 hn (levels h m)).comp hf
  unfold samplePair
  simpa only [Function.comp_def,F,restore,exitRow,recover,sampled,obs,
    best_output hmax hn,show index (scale m) 0 = 0 by simp [index]] using a

lemma dual_finite (hw : FairWeights μ w) (hl : GeoLimit μ w φ P k)
    (hs : QuadraticStrip P k ∧ QuadraticStrip P (transposed k))
    (hd : IsDyadic h) (hh : 0 < h) (hh' : h ≤ 1) (hb : LineBrownian Q 2 B)
    (strip : LatticeStrip) (hmax : RowMaximum) (hj : 0 ∈ J) :
    IdentDistrib (limitPairAt J k B h 0 false) (recover hj ∘ limitPairAt J k B h 0 true)
      (P.prod Q) (P.prod Q) := by
  have f := finite strip continuumCut hw hl hs hd hh hh' hb 0 false J
  have r := (finite strip continuumCut hw hl hs hd hh hh' hb 0 true J).continuous_comp
    (recover_cont hj)
  have r' : TendstoInDistribution (fun m => samplePair J w h false (φ m)) atTop
      (recover hj ∘ limitPairAt J k B h 0 true) (fun _ => μ.prod (law 0)) (P.prod Q) := by
    refine ⟨f.forall_aemeasurable,r.aemeasurable_limit,
      r.tendsto.congr' (Eventually.of_forall fun m => ?_)⟩
    apply Subtype.ext
    exact (recover_exact hw hmax hj h (φ m)).map_eq.symm
  exact ⟨f.aemeasurable_limit,r.aemeasurable_limit,tendstoInDistribution_unique _ f r'⟩

lemma pair_at (hw : FairWeights μ w) (hl : GeoLimit μ w φ P k)
    (hs : QuadraticStrip P k ∧ QuadraticStrip P (transposed k))
    (hd : IsDyadic h) (hh : 0 < h) (hh' : h ≤ 1) (hb : LineBrownian Q 2 B)
    (strip : LatticeStrip) (hmax : RowMaximum) (hj : 0 ∈ J) :
    IdentDistrib
      (fun q : Ω × S => (J.restrict (B q.2), J.restrict (fullOutput (k h q.1) (B q.2))))
      (fun q : Ω × S => (J.restrict (fun x =>
        reverseInput (k h q.1) (B q.2) x - reverseInput (k h q.1) (B q.2) 0),
        J.restrict (fun y => B q.2 y - reverseInput (k h q.1) (B q.2) 0))) (P.prod Q) (P.prod Q) := by
  have z (s : S) : motion B 0 s = B s := by funext x; simp [motion]
  have a (K b y) : action false K b y = fullOutput K b y := rfl
  have g := dual_finite hw hl hs hd hh hh' hb strip hmax hj
  unfold limitPairAt at g
  simp only [Function.comp_def,recover,z,a,action_neg,neg_sub_neg,← sub_eq_add_neg] at g
  exact g

end TetrominoDeposition.Goe.Geo.Tilt

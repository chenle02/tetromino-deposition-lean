/-
Le Chen. The distance-one estimate of V1 in W10 coordinates. The square-root
calculation follows Ring/PoissonEstimates/Range.lean (width_upper–30).
-/
module

public import TetrominoDeposition.Sh.AnchorSpatialMomentsTarget
public import TetrominoDeposition.Sh.AnchorTarget
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorMoment

open Graphical
open Cell (initialWindow)
open Speed

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

omit [IsProbabilityMeasure P] in
lemma sqrt_second {X : Ω → ℝ} (hm : MemLp X 2 P) :
    √(∫ ω, X ω ^ 2 ∂P) = lpNorm X 2 P := by
  rw [Real.sqrt_eq_rpow, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
    hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,Real.norm_eq_abs,Real.rpow_two,sq_abs,one_div]

lemma flat_score (hm : ScoreMaxima) {n : Counts} (hn : good n) (t : Time) (i : ℤ) :
    xi 1 n t 0 i = AnchorTest.free n t i := by
  simpa only [xi,AnchorTest.free,initialWindow,zero_mul,sub_zero] using
    (hm 1 ⟨zero_le_one,le_rfl⟩ n hn full i (initialWindow t) 0).1

lemma reflect_diff (h : AnchorLaws.{u}) (hn : Clocks P N) (t : Time) :
    IdentDistrib (fun ω => anchorScore N t 0 (-1) ω - anchorScore N t 0 0 ω)
      (fun ω => anchorScore N t 0 1 ω - anchorScore N t 0 0 ω) P P := by
  let f := fun X : AnchorField =>
    (X 1 (initialWindow t)).2 .output 0 - (X 0 (initialWindow t)).2 .output 0
  have hf : Measurable f := by fun_prop
  simpa only [Function.comp_def,f,reflectField,neg_zero,anchorField,anchorScore] using
    ((h 1 ⟨zero_lt_one,le_rfl⟩ Ω P N hn).2.2.1.comp hf)

lemma step_of_flat (h : AnchorLaws.{u}) (hm : ScoreMaxima) {C : ℝ → ℝ}
    (hf : AnchorFlatMoments.{u} C) : AnchorStep.{u} := by
  refine ⟨(C 2)^2,1,?_⟩
  intro Ω _ P _ N hn t ht D
  have ht' : 0 < (t : ℝ) := zero_lt_one.trans_le ht
  have hD : IdentDistrib D (fun ω => anchorScore N t 0 1 ω - anchorScore N t 0 0 ω) P P := by
    refine IdentDistrib.trans ?_ (reflect_diff h hn t)
    refine (IdentDistrib.of_ae_eq (reflect_diff h hn t).aemeasurable_fst ?_).symm
    filter_upwards [(depth_and_good hn).2] with ω hω
    simp only [D,flatAnchor,flat_score hm hω,anchorScore,AnchorTest.free]
  have hv := hf 2 (by norm_num) 1 le_rfl Ω P N hn t ht'
  norm_num at hv
  have hd := hD.symm.memLp_snd hv.1
  refine ⟨hd, (Real.sqrt_le_iff.mp ?_).2⟩
  rw [sqrt_second hd,← toReal_eLpNorm,hD.eLpNorm_eq,toReal_eLpNorm]
  exact hv.2

end TetrominoDeposition.Sh.AnchorMoment

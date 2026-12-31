/-
Le Chen. T:sh-order. The model of the scale tests from Q1 to Q3, and the inverse
scale with its tails from Q0 to Q4b and V1. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.InverseScale.Bound
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.InverseScale

open Graphical Cell

universe u

/-- The mean absolute deviation has one value for all rate-one clocks. -/
lemma mad_same {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {N : Ω → Counts}
    {N' : Ω' → Counts} (h : Clocks P N) (h' : Clocks Q N') (t : Time) :
    anchorMad P N t 0 = anchorMad Q N' t 0 := by
  have hd := (same_clocks h h').comp (flat_meas t 0)
  have hm : anchorMean P N t 0 = anchorMean Q N' t 0 := by
    unfold anchorMean
    rw [integral_congr_ae (anchor_flat h t 0), integral_congr_ae (anchor_flat h' t 0)]
    exact hd.integral_eq
  have ha := (hd.comp (show Measurable fun x : ℝ => |x - anchorMean Q N' t 0| by
    fun_prop)).integral_eq
  unfold anchorMad
  rw [hm]
  refine (integral_congr_ae ?_).trans (ha.trans (integral_congr_ae ?_))
  · filter_upwards [anchor_flat h t 0] with ω hω
    simp only [comp_def, hω]
  · filter_upwards [anchor_flat h' t 0] with ω hω
    simp only [comp_def, hω]

/-- The model of the scale tests. -/
theorem model_exists (hG : AnchorGrowth.{u}) (hS : AnchorStrict.{u}) :
    ∃ (g : ℝ → ℝ) (L : Time → ℝ) (ν : Measure (Profile ℝ)),
      Speed.{u} g ∧ Scales.Model.{u} g L ν := by
  obtain ⟨g, hg, ν, h₁, h₂, h₃⟩ := speed_exists hG hS
  obtain ⟨S, mS, P, hP, N, hN⟩ := clocks_exist.{u}
  refine ⟨g, fun t => anchorMad P N t 0, ν, hg, ?_, h₁, h₂, h₃, hg.convex, hg.lip, hg.even,
    hg.gain, ?_⟩
  · intro Ω _ Q _ M hM
    exact ⟨(hg.speed Ω Q M hM).1, fun t => mad_same hM hN t⟩
  · simpa using hg.lower 0

/-- **The inverse scale of V2 and the first two bounds of E:sh-variance-3.** -/
theorem tails_exist (hI : Scales.Inputs.{u}) (hQ : Scales.FlatPathTest.{u})
    (hV : AnchorSpatialMoments.{u}) :
    ∃ (g b : ℝ → ℝ) (ν : Measure (Profile ℝ)), Speed.{u} g ∧ AnchorInverse g b ∧
      AnchorAttains.{u} 0 ν ∧ AnchorGain.{u} (g 0) ν ∧ CommonPast.{u} 0 ν ∧
      ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < t₀ ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          anchorSpeed P N = g ∧ AnchorInverseTails P N (g 0) b C c t₀ := by
  obtain ⟨g, L, ν, hg, hm⟩ := model_exists hI.2.1 hI.2.2.2
  obtain ⟨c₀, -, C₀, -, -, -, hC₀, hF, hP, -⟩ := hV.1
  have hb := anchorInverse hg
  obtain ⟨C, c, t₀, hC, hc, ht, H⟩ := inverse_tails hI hQ hg hm hb hC₀ hF hP
  exact ⟨g, _, ν, hg, hb, hm.attains, hm.gain, hm.past, C, c, t₀, hC, hc, ht,
    fun Ω _ P _ N h => ⟨(hg.speed Ω P N h).1, H Ω P N h⟩⟩

end TetrominoDeposition.Sh.InverseScale

/-
Le Chen. T:sh-order, I3, L:sh-i3. I3a. The physical chord at tilt 4e. Book, Chapter 20.
Adapts Sh.Strict.PowerMean and Sh.AnchorConcentrated.
-/
module

public import TetrominoDeposition.Sh.UprightMeanPowerTarget
public import TetrominoDeposition.Sh.Bar
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.TwoPieces.ShJarProof

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh

open Graphical Cell Upright

namespace UprightStrict

universe u

/-- A bound on a higher norm bounds the first absolute moment. -/
lemma mean_of_norm {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : MemLp X 4 P) (hM : eLpNorm X 4 P ≤ ENNReal.ofReal b) :
    Integrable X P ∧ ∫ ω, |X ω| ∂P ≤ b := by
  have h1 : MemLp X 1 P := h.mono_exponent (by norm_num)
  refine ⟨memLp_one_iff_integrable.1 h1, ?_⟩
  have k := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ENNReal) ≤ 4)).trans hM)
  rw [ENNReal.toReal_ofReal hb] at k
  refine le_trans (le_of_eq ?_) k
  rw [eLpNorm_one_eq_lintegral_eNorm h1.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm h1.aestronglyMeasurable]
  rfl

lemma bar_clock : chordClock (Measure.dirac ((1, true) : Mark)) = 1 := by
  have e : chordClock (Measure.dirac ((1, true) : Mark)) =
      Landing.width (1, true) *
        (((Landing.width (1, true) : ℝ) - 1) / 2 + chordEdge (1, true)) := by
    unfold chordClock
    rw [Finset.sum_eq_single ((1, true) : Mark)]
    · simp
    · intro b _ hb
      simp [measureReal_def, hb.symm]
    · simp
  rw [e, show Landing.width ((1, true) : Mark) = 1 by decide +kernel]
  norm_num [chordEdge]

/-- The variance test concerns the physical integer height, before scaling. -/
lemma bar_large (hJ : LineVariance.EveryJarLower.{u}) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} (hN : Clocks P N) :
    ChordVarianceLarge P N (fun _ _ => (1, true)) := by
  obtain ⟨c, _, _, bars⟩ := TwoPieces.shJarTarget.{u} hJ
  obtain ⟨flat, all⟩ := bars Ω P N hN
  have k := (all _ flat).2.2.2
  intro M
  have e := (k.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).eventually_gt_atTop M
  refine Eventually.frequently (e.mono fun t ht => ?_)
  simp only [Function.comp, id, Real.toNNReal_coe] at ht
  exact ht

lemma support_zero {g : ℝ → ℝ} (hg : Upright.Speed.{u} g)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) :
    IsChordSlope (chordSpeed (Measure.dirac ((1,true) : Mark)) P N (fun _ _ => (1,true))) 0 := by
  have vel (q : ℝ) : velocity P N (fun _ _ => (1,true)) q = 4 * g (q/4) := by
    have h := (hg.2.2.2 Ω P N hn).1 (q/4)
    rw [show 4 * (q/4) = q by ring] at h
    linarith
  have low (q : ℝ) : g 0 ≤ g q := by
    have h := hg.2.1.2 (mem_univ q) (mem_univ (-q)) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul, hg.1] at h
    rw [show 1/2*q + 1/2*(-q) = 0 by ring] at h
    linarith
  intro q
  simp only [chordSpeed, bar_clock, div_one, vel, zero_div]
  linarith [low (q/4)]

end UprightStrict

open UprightStrict

/-- BAR1 I3a. A single power saving before the clocks and the tilt. -/
theorem uprightMeanPowerFromChord.{u} : UprightMeanPowerFromChord.{u} := by
  intro growth hV hJ
  obtain ⟨g, hg, _, _⟩ := growth.2.1
  obtain ⟨_, _, γ, U, C, hγ, _, hU, hC, k⟩ := hV (Measure.dirac ((1, true) : Mark))
    (by rw [bar_clock]; exact one_pos)
  refine ⟨min γ (1/8), U, C/4, lt_min hγ (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), hU, by positivity, ?_⟩
  intro Ω _ P _ N hN t ht e he
  have hi := TwoPieces.ShJar.inputs hN ((1,true) : Mark)
  have hb := k Ω P N _ hi ⟨0, by norm_num, by norm_num, support_zero hg hN⟩ (bar_large hJ hN)
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have he' : |4*e| ≤ U := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith
  have h4 := hb.2.1 t ht' (4*e) he' 0
  simp only [ChordNorm, chordScore, chordSpeed, chordTime, bar_clock, div_one, Real.toNNReal_coe] at h4
  let X := fun ω => scoreFromZero N (fun _ _ => (1,true)) .output (4*e) 0 t ω -
    t * velocity P N (fun _ _ => (1,true)) (4*e)
  have b0 : 0 ≤ C * (t:ℝ)^(1/2-γ) := by positivity
  have hX : ∫ ω, |X ω| ∂P ≤ C * (t:ℝ)^(1/2-γ) :=
    (mean_of_norm (X := X) b0 (by exact_mod_cast h4.1) (by exact_mod_cast h4.2)).2
  refine ⟨((hg.2.2.2 Ω P N hN).2 e).1 t 0, ?_⟩
  calc
    _ = ∫ ω, |X ω| / 4 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [search_event hN] with ω hw
      unfold Upright.field Growth.speed X scoreFromZero
      rw [(barConversion.2 _ hw.1).2.2.2 hw.2, ← mul_div_assoc, ← sub_div,
        abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    _ = (∫ ω, |X ω| ∂P) / 4 := integral_div _ _
    _ ≤ C * (t:ℝ)^(1/2-γ) / 4 := div_le_div_of_nonneg_right hX (by norm_num)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht' (sub_le_sub_left (min_le_left _ _) _)) hC.le)
        (by norm_num)

end TetrominoDeposition.Sh

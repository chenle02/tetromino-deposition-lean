/-
Le Chen. I8b. Book, Chapter 20. The integrated boundary identity at each price a/4.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Boundary
public import TetrominoDeposition.Bar.ScoreProof

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal Classical

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.Insertion

open Graphical Upright Bar
open BarTest (free)

variable {x : Counts} {s t : Time} {n : ℕ} {a i : ℤ}

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma excess (hc : Clocks P N) (t : Time) (n : ℕ) (a : ℤ) :
    barExcess P N t n a = 4 * Ties.hinge P N t n a := by
  unfold barExcess Ties.hinge
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [anchorLayer.1.2 Ω P N hc] with ω hω
  have H (j : ℤ) : barScore (N ω) t j = 4 * field N t 0 j ω := by
    have he := (barConversion.2 _ hω.1).2.2.2 hω.2 j (Cell.initialWindow t) .output 0
    rw [mul_zero] at he
    rw [barScore_eq_lineScore hω.1 hω.2]
    change _ = 4 * score (3/4) (N ω) full j (Cell.initialWindow t) .output 0
    rw [he]
    change _ = 4 * (Cell.lineScore (N ω) edgeMarks j (Cell.initialWindow t) .output 0 / 4)
    ring
  simp only [H,Ties.diff,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4),mul_zero]
  ring_nf

lemma identity (hg : BarExcessGain.{u}) (hc : Clocks P N) (t : Time) (hn : 1 ≤ n) (a : ℤ) :
    ENNReal.ofReal (Ties.gain P N t n a) =
      ∫⁻ r in Ioc (0:ℝ) t, ∫⁻ ω, ENNReal.ofReal (gainAt (N ω) t r.toNNReal n a) ∂P := by
  have he := (hg Ω P N hc t n hn a).2.symm
  rw [excess hc,excess hc,← mul_sub,ENNReal.ofReal_mul (by norm_num)] at he
  have h4 : ENNReal.ofReal 4 ≠ 0 := by norm_num
  suffices h : ENNReal.ofReal 4 * ENNReal.ofReal (Ties.gain P N t n a) =
      ENNReal.ofReal 4 * (∫⁻ r in Ioc (0:ℝ) t, ∫⁻ ω,
        ENNReal.ofReal (gainAt (N ω) t r.toNNReal n a) ∂P) by
    simpa only [ENNReal.inv_mul_cancel_left h4 ENNReal.ofReal_ne_top] using
      congrArg (fun z : ℝ≥0∞ => (ENNReal.ofReal 4)⁻¹ * z) h
  refine he.trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr_ae ((depth_and_good hc).2.mono fun _ hw =>
    collapse hw (Real.toNNReal_le_iff_le_coe.mpr hr.2) hn a)

end TetrominoDeposition.Sh.UprightSpatial.Moments.Insertion

/-
Le Chen. P:sh-chord B1. Scale and flat mean deficit. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Envelope
public import TetrominoDeposition.Sh.ChordEdge.Boxes.Travel
public import TetrominoDeposition.Cell.RealMeanBound

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time}

lemma mean_le_norm {Z : Ω → ℝ} (hZ : MemLp Z 80 P) :
    (∫ ω, Z ω ∂P) ≤ (eLpNorm Z 80 P).toReal := by
  calc
    _ ≤ |∫ ω, Z ω ∂P| := le_abs_self _
    _ ≤ ∫ ω, ‖Z ω‖ ∂P := abs_integral_le_integral_abs
    _ = lpNorm Z 1 P := (lpNorm_one_eq_integral_norm hZ.aestronglyMeasurable).symm
    _ ≤ _ := ENNReal.toReal_mono hZ.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 80))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma scale_one (hr : 1 ≤ r) : 1 ≤ scale μ P N B v T r :=
  one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_rpow hr (by norm_num))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma scale_upper (h : BddAbove (sizeAt μ P N B v '' Icc 1 T)) (hr : r ∈ Icc 1 T) :
    pairNorm μ P N B v r ≤ scale μ P N B v T r := by
  have hp : 0 < r := zero_lt_one.trans_le hr.1
  have he : sizeAt μ P N B v r ≤ K μ P N B v T :=
    (le_csSup h (mem_image_of_mem _ hr)).trans (le_max_right _ _)
  have hm := mul_le_mul_of_nonneg_right he (Real.rpow_pos_of_pos hp (1/16)).le
  rw [sizeAt, mul_comm (r ^ (-(1/16) : ℝ)),mul_assoc,← Real.rpow_add hp,
    neg_add_cancel,Real.rpow_zero,mul_one] at hm
  exact hm

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma scaled_X (hs : Sizes μ P N B v) (hr : 1 ≤ r) (hT : r ≤ T) :
    MemLp (X μ N B v r) 80 P ∧
      eLpNorm (X μ N B v r) 80 P ≤ ENNReal.ofReal (scale μ P N B v T r) := by
  obtain ⟨hx,_,_,hn,_⟩ := (hs T (hr.trans hT)).2 r ⟨hr,hT⟩
  exact ⟨hx,(ENNReal.ofReal_toReal hx.eLpNorm_ne_top).symm.trans_le
    (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans hn))⟩

theorem sizes (hμ : 0 < chordClock μ) (h : Inputs μ P N B) :
    Sizes μ P N B (chordSpeed μ P N B 0) := by
  intro T _
  let v := chordSpeed μ P N B 0
  obtain ⟨hb,hm⟩ := pair_bound hμ h T v
  refine ⟨hb,?_⟩
  intro r hr
  obtain ⟨hx,hy⟩ := hm r hr
  have hu := scale_upper hb hr
  have hi : Integrable (chordScore μ N B r 0 0) P := fromZero_int h .output 0 0 _
  refine ⟨hx,hy,scale_one hr.1,hu,hi,?_,?_⟩
  · have he : r * chordSpeed μ P N B 0 = lineSpeed P N B .output 0 * (chordTime μ r : ℝ) := by
      rw [duration hμ (zero_le_one.trans hr.1),chordSpeed,velocity]; ring
    rw [he]
    exact sub_nonneg.mpr (mean_below_speed h .output 0 0 _)
  · have he := integral_mono ((integrable_const (r*v)).sub hi)
      (hy.integrable (by norm_num)) (fun ω => le_max_left _ _)
    simp only [Pi.sub_apply] at he
    rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul] at he
    exact he.trans ((mean_le_norm hy).trans ((le_max_right _ _).trans hu))

end TetrominoDeposition.Sh.ChordEdge.Boxes

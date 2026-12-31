/-
Le Chen. P:sh-chord B5. Square bounds at an ordinary output and the enlarged time. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Cuts

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.FullMoment

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {r T v M C L c q b ε η d δ A H u a s : ℝ} {n k m : ℕ} {t : Time}

/-- The small second moment at the speed gives a uniform relative tail. -/
lemma flat_tail (hf : SmallFlat μ P N B v) (hb : 0 < b) (hη : 0 < η) :
    ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T →
      P.real {ω | b * scale μ P N B v T r ≤ |chordScore μ N B r 0 0 ω - r*v|} ≤ η := by
  filter_upwards [hf (b*Real.sqrt η) (by positivity),eventually_ge_atTop 1] with r h hr
  intro T hT
  let M := scale μ P N B v T r
  let Z := fun ω => chordScore μ N B r 0 0 ω - r*v
  have hM : 0 < M := zero_lt_one.trans_le (Boxes.scale_one hr)
  obtain ⟨hi,hu⟩ := h T hT 0
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω => sq_nonneg (Z ω)) hi ((b*M)^2)
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (b*M)^2)
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _))
    (sq_nonneg _)) ((hm.trans hu).trans_eq ?_)
  · intro ω hw
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ b*M)
      (show b*M ≤ |Z ω| from hw) 2).trans_eq (sq_abs _)
  · change (b*Real.sqrt η*M)^2 = (b*M)^2*η
    rw [mul_pow,mul_pow,Real.sq_sqrt hη.le]
    ring

lemma lower_tail (hf : SmallFlat μ P N B v) (hb : 0 < b) (hη : 0 < η) :
    ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T →
      P.real {ω | b * scale μ P N B v T r ≤ Y μ N B v r ω} ≤ η := by
  filter_upwards [flat_tail hf hb hη] with r h
  intro T hT
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (h T hT)
  intro ω hω
  change b * scale μ P N B v T r ≤ |chordScore μ N B r 0 0 ω - r*v|
  refine le_trans (show b * scale μ P N B v T r ≤ Y μ N B v r ω from hω) ?_
  unfold Y
  exact max_le (by rw [← neg_sub]; exact neg_le_abs _) (abs_nonneg _)

omit [IsProbabilityMeasure P] in
lemma scale_extend (hr : 0 < r) (ha : 0 ≤ a) (har : a ≤ r) :
    scale μ P N B v T (r+a) ≤ 2 * scale μ P N B v T r := by
  have h : (r+a)^(1/16:ℝ) ≤ 2 * r^(1/16:ℝ) := by
    refine le_trans (Real.rpow_le_rpow (by positivity)
      (by linarith : r+a ≤ 2*r) (by norm_num : (0:ℝ) ≤ 1/16)) ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  unfold scale
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left h (zero_le_one.trans (le_max_left _ _))

/-- Pick a fixed ratio before choosing the horizon or the duration. -/
lemma shrink (hC : 0 < C) (hb : 0 < b) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ C*a^(1/16:ℝ) ≤ b/2 := by
  let x := min 1 (b/2/C)
  have hx : 0 < x := lt_min one_pos (by positivity)
  refine ⟨x^16,by positivity,pow_le_one₀ hx.le (min_le_left _ _),?_⟩
  rw [← Real.rpow_natCast,← Real.rpow_mul hx.le,show ((16:ℕ):ℝ)*(1/16)=1 by norm_num,
    Real.rpow_one]
  exact (le_div_iff₀' hC).mp (min_le_right _ _)

end TetrominoDeposition.Sh.ChordEdge.FullMoment

/-
Le Chen. T4 of the short route, eighth part: the maximal inequality for sums of independent
geometric variables, in both directions, from the maximal bound of Chapter 1 (Mix/RedrawMax).
-/
module

public import TetrominoDeposition.Goe.GeoTail.Upper
public import TetrominoDeposition.Mix.RedrawMax
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Goe.GeoTail

/-- The mean of the geometric law of ratio s. -/
def mean (s : ℝ) : ℝ := s / (1 - s)

/-- **The centred moment**, for tilts of both signs. -/
lemma centred_moment {s x : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 9 / 10) (hx : |x| ≤ 1 / 40) :
    ∫⁻ k, ENNReal.ofReal (Real.exp (x * ((k : ℝ) - mean s))) ∂geo s ≤
      ENNReal.ofReal (Real.exp (200 * x ^ 2)) := by
  have p : 0 < 1 - s := by linarith
  have M0 : 0 ≤ mean s := div_nonneg s0 p.le
  have M9 : mean s ≤ 9 := by rw [mean, div_le_iff₀ p]; linarith
  set M := mean s with hM
  have sM : s = M * (1 - s) := by rw [hM, mean, div_mul_cancel₀ _ p.ne']
  have a := Real.abs_exp_sub_one_sub_id_le (x := x) (by linarith)
  obtain ⟨y, hy⟩ : ∃ y, y = M * (Real.exp x - 1) := ⟨_, rfl⟩
  have x2 : x ^ 2 ≤ 1 / 40 * |x| := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg x)
  have e1 : |Real.exp x - 1| ≤ 41 / 40 * |x| := by
    have := abs_add_le (Real.exp x - 1 - x) x
    rw [sub_add_cancel] at this
    linarith
  have y1 : |y| ≤ 9 * (41 / 40 * |x|) := by
    rw [hy, abs_mul, abs_of_nonneg M0]
    exact mul_le_mul M9 e1 (abs_nonneg _) (by norm_num)
  have yh : y ≤ 1 / 4 := by linarith [le_abs_self y]
  have y2 : y ^ 2 ≤ 90 * x ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg y) y1 2
    rw [sq_abs, show (9 * (41 / 40 * |x|)) ^ 2 = (369 / 40) ^ 2 * |x| ^ 2 by ring, sq_abs] at this
    linarith [sq_nonneg x]
  have yx : y ≤ M * x + 9 * x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (abs_le.1 a).2 M0
    have h' := mul_le_mul_of_nonneg_right M9 (sq_nonneg x)
    rw [hy]; linarith
  have q : 0 < 1 - y := by linarith
  have den : 1 - s * Real.exp x = (1 - s) * (1 - y) := by
    rw [hy]; linear_combination (1 - Real.exp x) * sM
  have lt : s * Real.exp x < 1 := by nlinarith [mul_pos p q]
  have e (k : ℕ) : ENNReal.ofReal (Real.exp (x * ((k : ℝ) - M))) =
      ENNReal.ofReal (Real.exp (-(x * M))) * ENNReal.ofReal (Real.exp x ^ k) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 2; ring
  simp_rw [e]
  rw [lintegral_const_mul _ (measurable_of_countable _),
    geo_moment s0 (by linarith) (Real.exp_pos x).le lt, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [den, div_mul_eq_div_div, div_self p.ne']
  have b : 1 / (1 - y) ≤ Real.exp (y / (1 - y)) := by
    have := Real.add_one_le_exp (y / (1 - y))
    refine le_trans (le_of_eq ?_) this
    field_simp; ring
  have c : y / (1 - y) ≤ y + 4 / 3 * y ^ 2 := by
    rw [div_le_iff₀ q]; nlinarith [sq_nonneg y]
  calc Real.exp (-(x * M)) * (1 / (1 - y))
      ≤ Real.exp (-(x * M)) * Real.exp (y / (1 - y)) :=
        mul_le_mul_of_nonneg_left b (Real.exp_pos _).le
    _ = Real.exp (-(x * M) + y / (1 - y)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (200 * x ^ 2) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg x])

/-- The first j terms of p numbers. -/
def partSum {p : ℕ} (x : Fin p → ℕ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, if h : i < p then (x ⟨i, h⟩ : ℝ) else 0

/-- **The maximal inequality.** With a tilt x > 0 it bounds the sums from above, with x < 0
from below. -/
theorem walk_max {s x : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 9 / 10) (hx : |x| ≤ 1 / 40) (p : ℕ) (t : ℝ) :
    Measure.pi (fun _ : Fin p => geo s)
        {y | ∃ j ≤ p, t ≤ x * (partSum y j - j * mean s)} ≤
      ENNReal.ofReal (Real.exp (200 * p * x ^ 2 - t)) := by
  have : IsProbabilityMeasure (geo s) := geo_prob s0 (by linarith)
  let Q : Measure (ℕ → ℕ) := Measure.infinitePi fun _ => geo s
  have law (i : ℕ) : MeasurePreserving (fun y : ℕ → ℕ => y i) Q (geo s) :=
    measurePreserving_eval_infinitePi (fun _ => geo s) i
  have ind : iIndepFun (fun (i : ℕ) (y : ℕ → ℕ) => y i) Q :=
    iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id
  have cut : Q.map (fun y (i : Fin p) => y i) = Measure.pi fun _ : Fin p => geo s :=
    map_eq_pi (Y := fun (i : Fin p) (y : ℕ → ℕ) => y i) (ind.precomp Fin.val_injective)
      fun i => (law i).hasLaw
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i y => x * ((y i : ℝ) - mean s)
  have mg : Measurable fun k : ℕ => x * ((k : ℝ) - mean s) := measurable_of_countable _
  have mX (i : ℕ) : Measurable (X i) := mg.comp (measurable_pi_apply i)
  have iX : iIndepFun X Q := ind.comp (fun _ k => x * ((k : ℝ) - mean s)) fun _ => mg
  have max := Mix.maximal_sum (v := fun _ => 200 * x ^ 2) mX iX (fun _ => by positivity)
    (fun i => by
      have := centred_moment s0 s1 hx
      rwa [← (law i).lintegral_comp (measurable_of_countable _)] at this) t p
  rw [← cut, Measure.map_apply (measurable_pi_iff.2 fun i : Fin p => measurable_pi_apply (i : ℕ))
    (Set.to_countable _).measurableSet]
  refine (measure_mono ?_).trans (max.trans (le_of_eq ?_))
  · rintro y ⟨j, hj, h⟩
    refine ⟨j, hj, h.trans (le_of_eq ?_)⟩
    have e : partSum (fun i : Fin p => y i) j = ∑ i ∈ Finset.range j, (y i : ℝ) :=
      Finset.sum_congr rfl fun i hi => dite_eq_left ((Finset.mem_range.1 hi).trans_le hj)
    simp only [X]
    rw [e, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 2; ring

end TetrominoDeposition.Goe.GeoTail

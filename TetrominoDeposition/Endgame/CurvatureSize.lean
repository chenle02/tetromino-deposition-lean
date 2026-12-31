/-
Le Chen. Rescale both factors of the covariance at the observation radius. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureSections

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0} {D : LocalData Ω}

def Second (μ : Measure Ω) (f : Ω → ℝ) (C b : ℝ) : Prop :=
  MemLp f 2 μ ∧ (∫ w, f w ^ 2 ∂μ) ≤ C * b^2

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
lemma gain_second (hl : LocalBounds P D ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, Second (P.prod ν) (D.gain t 0) C (D.B t) := by
  obtain ⟨C, hc, hf⟩ := hl.1 2 (by norm_num)
  refine ⟨C, hc, ?_⟩
  filter_upwards [hf] with t h
  have hs : (t : Time) ≤ 2 * (t : Time) := by rw [two_mul]; exact le_add_of_nonneg_right bot_le
  have hb := (h t hs 0).2.2
  simp only [Real.rpow_two, sq_abs] at hb
  exact ⟨gain_L2 hl t, hb⟩

omit [IsProbabilityMeasure P] in
lemma young {f g : Ω → ℝ} {A H b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hf : Second P f A b) (hi : Integrable (fun w => (g w)^2) P)
    (hg : (∫ w, (g w)^2 ∂P) ≤ H * r^2) :
    |∫ w, f w * g w ∂P| ≤ (A+H) * b * r := by
  apply le_of_mul_le_mul_left _ (show 0 < r*b by positivity)
  have h₁ : Integrable (fun w => r^2 * (f w)^2) P := hf.1.integrable_sq.const_mul _
  have h₂ : Integrable (fun w => b^2 * (g w)^2) P := hi.const_mul _
  rw [← abs_of_pos (mul_pos hr hb), ← abs_mul, ← integral_const_mul, ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (h₁.add h₂) ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, abs_of_pos (mul_pos hr hb)]
    linarith only [mul_le_mul_of_nonneg_left hf.2 (sq_nonneg r),
      mul_le_mul_of_nonneg_left hg (sq_nonneg b)]
  · filter_upwards with w
    rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
    constructor
    · nlinarith only [sq_nonneg (r*f w + b*g w), sq_nonneg (r*f w), sq_nonneg (b*g w)]
    · nlinarith only [sq_nonneg (r*f w - b*g w), sq_nonneg (r*f w), sq_nonneg (b*g w)]

lemma covariance_size (hw : Gaussian.Walk ν d) {A b : ℝ} (hb : 0 < b)
    {f : Ω × Profile ℝ → ℝ} (hf : Second (P.prod ν) f A b) {r : ℕ} (hr : 0 < (r:ℝ)) :
    |covariance f (squareInc r) (P.prod ν)| ≤ (A + fourth d) * b * r := by
  rw [← integral_row hw hf.1 r]
  have he := integral_prod _ (test_product hw hf.1 r)
  rw [show (∫ w, row ν d f r w ∂P) = _ from he.symm]
  have hi : Integrable (fun w => (test r d w.2)^2) (P.prod ν) :=
    (test_second hw r).1.comp_snd P
  have hg : (∫ w, (test r d w.2)^2 ∂P.prod ν) ≤ fourth d * (r : ℝ)^2 := by
    rw [integral_fun_snd (fun X => (test r d X)^2), probReal_univ, one_smul]
    exact (test_second hw r).2
  exact young (P := P.prod ν) (f := f) (g := fun w => test r d w.2) hb hr hf hi hg

lemma gainCov_size (hw : Gaussian.Walk ν d) (hs : Scales D) (hl : LocalBounds P D ν) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, D.width t ≤ r →
      |D.gainCov P ν t r| ≤ A * D.B t * r := by
  obtain ⟨_, _, hb⟩ := hs
  obtain ⟨A, hA, he⟩ := gain_second hl
  refine ⟨A + fourth d, add_pos hA (fourth_pos d), ?_⟩
  filter_upwards [hb, he] with t hB hf r hr
  have hp := zero_lt_one.trans_le hB.1
  exact covariance_size hw hp hf ((sq_pos_of_pos hp).trans_le hr)

end TetrominoDeposition.Endgame.Curvature

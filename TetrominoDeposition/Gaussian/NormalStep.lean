/-
Le Chen. Taylor expansion against a single independent normal displacement. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.GaussMoments
public import TetrominoDeposition.Gaussian.StepSizes
public import TetrominoDeposition.Gaussian.SoftTaylor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

def thirdAbs (D : ℝ≥0) := ∫ z, |z|^3 ∂gaussianReal 0 D

lemma thirdAbs_nonneg (D : ℝ≥0) : 0 ≤ thirdAbs D :=
  integral_nonneg (fun _ => by positivity)

lemma normal_step (D : ℝ≥0) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {τ A : ℝ} (ht : 0 < τ) (ha : 0 < A) (c : ℝ)
    (hr : Real.sqrt ((d:ℝ)/n) ≤ τ^3) :
    let ρ := gaussianReal 0 (d * D)
    let F := fun z : ℝ => soft τ A (z / Real.sqrt n + c)
    |(soft τ A c + bend τ A c * ((d:ℝ)/n * D) / 2) - (∫ z, F z ∂ρ)| ≤
      thirdAbs D * ((d:ℝ)/n * τ) := by
  let ρ := gaussianReal 0 (d * D)
  let s := Real.sqrt n
  let F := fun z : ℝ => soft τ A (z / s + c)
  let T := fun z : ℝ => soft τ A c + share τ A c * (z / s) + bend τ A c * (z^2 / s^2) / 2
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hs : 0 < s := Real.sqrt_pos.mpr hn'
  obtain ⟨h₁,e₁⟩ := gauss_first d D
  obtain ⟨h₂,e₂⟩ := gauss_second d D
  obtain ⟨h₃,e₃⟩ := gauss_abs_moment d D 3
  have hi : Integrable F ρ := by
    have hm : Measurable F :=
      measurable_const.mul (measurable_const.add
        ((((measurable_id.div_const s).add measurable_const).div_const τ).exp)).log
    refine ((h₁.div_const s).abs.add (integrable_const |soft τ A c|)).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have he : |F z - soft τ A c| ≤ |z / s| := by
      simpa only [add_sub_cancel_right] using soft_lip ht ha (z/s+c) c
    rw [Real.norm_eq_abs]
    simpa only [sub_zero,Pi.add_apply] using
      ((abs_sub_le (F z) (soft τ A c) 0).trans (add_le_add_left he _))
  have hL := (h₁.div_const s).const_mul (share τ A c)
  have hQ := ((h₂.div_const (s^2)).const_mul (bend τ A c)).div_const 2
  have hT : Integrable T ρ := ((integrable_const _).add hL).add hQ
  have eT : (∫ z, T z ∂ρ) = soft τ A c + bend τ A c * ((d:ℝ)/n * D) / 2 := by
    unfold T ρ
    have hLC : Integrable (fun x => soft τ A c + share τ A c * (x/s)) (gaussianReal 0 (d*D)) :=
      (integrable_const _).add hL
    rw [integral_add hLC hQ, integral_add (integrable_const _) hL,
      integral_const_mul,integral_div,e₁,integral_div,integral_const_mul,integral_div,e₂,
      show s^2 = (n:ℝ) from Real.sq_sqrt hn'.le]
    simp only [integral_const,probReal_univ,one_smul]
    ring
  change |soft τ A c + _ - (∫ z, F z ∂ρ)| ≤ _
  rw [← eT,abs_sub_comm,← integral_sub hi hT,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((h₃.div_const (s^3)).div_const (τ^2)) ?_).trans ?_
  · filter_upwards with z
    have he := soft_taylor ht ha c (z/s)
    rw [add_comm c (z/s),div_pow,abs_div,abs_of_pos hs,div_pow] at he
    rw [Real.norm_eq_abs]
    unfold F T
    convert he using 2
    ring
  · rw [integral_div,integral_div,e₃]
    have he : (Real.sqrt d)^3 * thirdAbs D / s^3 / τ^2 =
        thirdAbs D * (((d:ℝ)/n) * (Real.sqrt ((d:ℝ)/n) / τ^2)) := by
      rw [show (Real.sqrt d)^3 * thirdAbs D / s^3 =
        thirdAbs D * Real.sqrt ((d:ℝ)/n)^3 by
          rw [Real.sqrt_div (Nat.cast_nonneg _),div_pow]; unfold s; ring,
        pow_succ,Real.sq_sqrt (by positivity : 0 ≤ (d:ℝ)/n)]
      ring
    exact he.le.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (root_div ht hr) (by positivity)) (thirdAbs_nonneg D))

end TetrominoDeposition.Gaussian

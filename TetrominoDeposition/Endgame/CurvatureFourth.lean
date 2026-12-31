/-
Le Chen. An integrable square and fourth moment for the walk increment. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureWalk

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0}

def fourth (d : ℝ≥0) : ℝ := 4 * (∫ z, |z|^4 ∂gaussianReal 0 d) + 1

lemma fourth_pos (d : ℝ≥0) : 0 < fourth d := by
  have hi : 0 ≤ ∫ z, |z|^4 ∂gaussianReal 0 d := integral_nonneg fun _ => by positivity
  unfold fourth
  positivity

lemma delta_fourth (hw : Gaussian.Walk ν d) (r : ℕ) :
    Integrable (fun X => (deltaWalk r X ^ 2)^2) ν ∧
    (∫ X, (deltaWalk r X ^ 2)^2 ∂ν) ≤ fourth d * r^2 := by
  obtain ⟨hi, hh⟩ := Gaussian.gauss_abs_moment (2*r) d 4
  have hl := delta_law hw r
  have h₁ := hl.integrable_comp hi
  have h₂ := (hl.integral_comp hi.aestronglyMeasurable).trans hh
  have he (z : ℝ) : |z|^4 = (z^2)^2 := by rw [show 4 = 2*2 by rfl, pow_mul, sq_abs]
  simp only [he] at h₁
  refine ⟨h₁, ?_⟩
  simp only [comp_apply, he] at h₂
  unfold fourth
  simp only [he]
  rw [h₂, show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
  push_cast
  linarith only [sq_nonneg (r : ℝ)]

def squareInc (r : ℕ) (w : Ω × Profile ℝ) := deltaWalk r w.2 ^ 2

lemma square_mem (P : Measure Ω) [IsProbabilityMeasure P] (hw : Gaussian.Walk ν d) (r : ℕ) :
    MemLp (squareInc r) 2 (P.prod ν) := by
  have hm : Measurable (squareInc (Ω := Ω) r) := by
    unfold squareInc deltaWalk
    fun_prop
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ((delta_fourth hw r).1.comp_snd P)

lemma square_mean (P : Measure Ω) [IsProbabilityMeasure P] (hw : Gaussian.Walk ν d) (r : ℕ) :
    (∫ w, squareInc r w ∂P.prod ν) = 2 * r * (d : ℝ) := by
  unfold squareInc
  rw [integral_fun_snd (fun X => deltaWalk r X ^ 2), probReal_univ, one_smul, (delta_second hw r).2]

end TetrominoDeposition.Endgame.Curvature

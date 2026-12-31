/-
Le Chen. Coordinate means and absolute moments on a block. Book, Chapter 16. The comparison
follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.WalkSegment
public import TetrominoDeposition.Gaussian.GaussMoments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {ν : Law} [IsProbabilityMeasure ν] {D : ℝ≥0}

lemma walk_segment_mean (hw : Walk ν D) {x y : ℤ} (h : x ≤ y) :
    Integrable (fun Y : Profile ℝ => Y y - Y x) ν ∧
    (∫ Y : Profile ℝ, Y y - Y x ∂ν) = 0 := by
  obtain ⟨d, rfl⟩ := Int.le.dest h
  have hl := walk_segment_law hw x d
  exact ⟨hl.integrable (gauss_first d D).1, hl.integral_eq.trans (gauss_first d D).2⟩

lemma walk_mean (hw : Walk ν D) (x : ℤ) :
    Integrable (fun Y : Profile ℝ => Y x) ν ∧ (∫ Y : Profile ℝ, Y x ∂ν) = 0 := by
  rcases le_total 0 x with hx | hx
  · obtain ⟨hi,he⟩ := walk_segment_mean hw hx
    have ha : (fun Y : Profile ℝ => Y x) =ᵐ[ν] fun Y => Y x - Y 0 :=
      hw.1.mono fun Y hY => by simp [hY]
    exact ⟨hi.congr ha.symm,(integral_congr_ae ha).trans he⟩
  · obtain ⟨hi,he⟩ := walk_segment_mean hw hx
    have ha : (fun Y : Profile ℝ => Y x) =ᵐ[ν] fun Y => -(Y 0 - Y x) :=
      hw.1.mono fun Y hY => by simp [hY]
    refine ⟨hi.neg.congr ha.symm,?_⟩
    rw [integral_congr_ae ha, integral_neg, he, neg_zero]

/-- The moment order may depend on the decay exponent, before the
window and the offers are chosen. -/
lemma walk_segment_moment (hw : Walk ν D) {x y : ℤ} {d : ℕ}
    (hl : x ≤ y) (hu : y ≤ x+d) (p : ℕ) :
    Integrable (fun Y : Profile ℝ => |Y y - Y x|^p) ν ∧
    (∫ Y : Profile ℝ, |Y y - Y x|^p ∂ν) ≤
      (Real.sqrt d)^p * ∫ z : ℝ, |z|^p ∂gaussianReal 0 D := by
  obtain ⟨k, rfl⟩ := Int.le.dest hl
  have hm := walk_segment_law hw x k
  obtain ⟨hi,he⟩ := gauss_abs_moment k D p
  refine ⟨hm.integrable_comp hi, (hm.integral_comp hi.aestronglyMeasurable).trans_le
    (he.trans_le ?_)⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt (by exact_mod_cast (show k ≤ d by omega))) _)
    (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _)

end TetrominoDeposition.Gaussian

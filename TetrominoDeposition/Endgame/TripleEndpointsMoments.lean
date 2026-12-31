/-
Le Chen. Uniform absolute moments of scaled Gaussian variables. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleEndpointsLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame.Triple.Endpoint

lemma scaled_law (D : ℝ≥0) (k : ℕ) :
    HasLaw (fun x : ℝ => Real.sqrt k * x) (gaussianReal 0 (k * D)) (gaussianReal 0 D) := by
  have hi : HasLaw id (gaussianReal 0 D) (gaussianReal 0 D) := ⟨aemeasurable_id, Measure.map_id⟩
  have h := gaussianReal_const_mul hi (Real.sqrt k)
  have he : NNReal.mk (Real.sqrt k ^ 2) (sq_nonneg _) = k := by
    ext
    simp
  rw [mul_zero, he] at h
  exact h

lemma absolute_moment (D : ℝ≥0) {q : ℕ} (hq : 1 ≤ q) :
    Integrable (fun x : ℝ => |x| ^ q) (gaussianReal 0 D) := by
  have h : MemLp id (↑q) (gaussianReal 0 D) := memLp_id_gaussianReal' _ (by simp)
  simpa only [id_eq, Real.norm_eq_abs] using h.integrable_norm_pow (by omega)

/-- Choose one constant before the length, either sign and both sample laws. -/
lemma uniform_moment (D : ℝ≥0) {q : ℕ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      Integrable (fun x : ℝ => |x| ^ q) (gaussianReal 0 (k * D)) ∧
      (∫ x : ℝ, |x| ^ q ∂gaussianReal 0 (k * D)) ≤ C * Real.sqrt k ^ q := by
  let A := ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 D
  have hA : 0 ≤ A := integral_nonneg fun _ => by positivity
  refine ⟨A + 1, by positivity, fun k => ?_⟩
  have h := absolute_moment (k * D) hq
  refine ⟨h, ?_⟩
  rw [← (scaled_law D k).integral_comp h.aestronglyMeasurable]
  simp only [Function.comp_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    integral_const_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

lemma at_scale {ι : Type} {i : ι} {ω : ℕ → Measure (ι → ℝ)} {r : ℕ → ℕ} {D : ℝ≥0}
    (h : ∀ᶠ n : ℕ in atTop, HasLaw (fun x => x i) (gaussianReal 0 (r n * D)) (ω n)) :
    AtScale ω i (fun n => Real.sqrt (r n)) := by
  intro q hq
  obtain ⟨C, hC, hc⟩ := uniform_moment D hq
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨hi, hb⟩ := hc (r n)
  exact ⟨hn.integrable_comp hi, (hn.integral_comp hi.aestronglyMeasurable).trans_le hb⟩

end TetrominoDeposition.Endgame.Triple.Endpoint

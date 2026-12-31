/-
Le Chen. Integrating the fixed-exterior estimate on the original film. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripTruncationSection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripTruncation

variable {ρ : Measure Film} [IsProbabilityMeasure ρ]
  {X : Film → Film → Film} {w G U : Film → ℝ} {D : ℤ → Film → ℝ}
  {Δ : Film × Film × Film → ℝ} {K : ℕ}

omit [IsProbabilityMeasure ρ] in
lemma term_int (hg : MemLp G 2 ρ) (hw : Measurable w)
    (hb : ∀ᵐ f ∂ρ, 0 ≤ w f ∧ w f ≤ 1) (hu : MemLp U 2 ρ) :
    Integrable (term G w U) ρ := by
  have hw' : ∀ᵐ f ∂ρ, ‖w f‖ ≤ 1 := by
    filter_upwards [hb] with f hf
    rw [Real.norm_eq_abs, abs_of_nonneg hf.1]
    exact hf.2
  unfold term
  simpa only [Pi.mul_apply, ← mul_assoc, mul_right_comm] using
    (hg.integrable_mul hu).mul_bdd hw.aestronglyMeasurable hw'

lemma integrate (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ)
    (hg : MemLp G 2 ρ) (hw : Measurable w) (hb : ∀ᵐ f ∂ρ, 0 ≤ w f ∧ w f ≤ 1)
    (hu : MemLp U 2 ρ) (hd : ∀ i, MemLp (D i) 2 ρ)
    (hΔ : MemLp Δ 2 (ρ.prod (ρ.prod ρ)))
    (h : ∀ᵐ f ∂ρ, |fresh ρ X (term G w U) f -
        ∑ i ∈ shifts K, fresh ρ X (term G w (D i)) f|^2 ≤
      (∫ p, Δ (f,p) ^ 2 ∂ρ.prod ρ) * fresh ρ X (fun g => U g ^ 2) f) :
    |pairing ρ G (w * U) - ∑ i ∈ shifts K, pairing ρ G (w * D i)|^2 ≤
      (∫ p, Δ p ^ 2 ∂ρ.prod (ρ.prod ρ)) * (∫ f, U f ^ 2 ∂ρ) := by
  obtain ⟨hi,ei⟩ := disintegrate hx (term_int hg hw hb hu)
  have hj (i : ℤ) := disintegrate hx (term_int hg hw hb (hd i))
  obtain ⟨hu',eu⟩ := disintegrate hx hu.integrable_sq
  have hsum := fun (i : ℤ) (_ : i ∈ shifts K) => (hj i).1
  have cost := cauchy (hi.sub (integrable_finsetSum _ hsum))
    hΔ.integrable_sq.integral_prod_left hu'
    (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun _ => integral_nonneg fun _ => sq_nonneg _) h
  simp only [Pi.sub_apply] at cost
  rw [integral_sub hi (integrable_finsetSum _ hsum), integral_finsetSum _ hsum,
    ei, eu, ← integral_prod _ hΔ.integrable_sq] at cost
  simp_rw [fun i => (hj i).2] at cost
  exact cost

end StripTruncation

end TetrominoDeposition.Cell

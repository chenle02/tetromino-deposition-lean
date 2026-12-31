/-
Le Chen. P:sh-chord A4c. Integrate conditional errors by Cauchy–Schwarz. Book, Chapters 14 and
20. Adapted from Cell/StripTruncationCauchy and StripTruncationAverage.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Division.Energy
public import TetrominoDeposition.Cell.PairingCost

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (pairing_bound shifts pairing)

namespace Marked

namespace Truncation

variable {ρ : Measure Film}
  {A B L : Film → ℝ}

lemma root_two (ha : Integrable A ρ) (hna : ∀ f, 0 ≤ A f) :
    MemLp (fun f => Real.sqrt (A f)) 2 ρ ∧
    (∫ f, Real.sqrt (A f) ^ 2 ∂ρ) = ∫ f, A f ∂ρ := by
  have hm := (Real.continuous_sqrt.measurable.comp_aemeasurable ha.aemeasurable)
  have h : (fun f => Real.sqrt (A f) ^ 2) = A := funext fun f => Real.sq_sqrt (hna f)
  exact ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (h.symm ▸ ha),
    by rw [h]⟩

/-- Take square roots before integrating the bounds on individual exteriors. -/
lemma cauchy (hl : Integrable L ρ) (ha : Integrable A ρ) (hb : Integrable B ρ)
    (hna : ∀ f, 0 ≤ A f) (hnb : ∀ f, 0 ≤ B f)
    (h : ∀ᵐ f ∂ρ, |L f|^2 ≤ A f * B f) :
    |∫ f, L f ∂ρ|^2 ≤ (∫ f, A f ∂ρ) * (∫ f, B f ∂ρ) := by
  obtain ⟨hx, ex⟩ := root_two ha hna
  obtain ⟨hy, ey⟩ := root_two hb hnb
  refine le_trans (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
    (pairing_bound hx hy ex.le ey.le)
  refine abs_integral_le_integral_abs.trans (le_trans ?_ (le_abs_self _))
  refine integral_mono_ae hl.abs (hx.integrable_mul hy) ?_
  filter_upwards [h] with f hf
  have he := Real.sqrt_le_sqrt hf
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (hna f)] at he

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

end Truncation

end Marked

end TetrominoDeposition.Sh.Link

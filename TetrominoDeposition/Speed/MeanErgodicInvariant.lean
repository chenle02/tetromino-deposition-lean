/-
Le Chen. The L¹ limit of the Birkhoff averages is invariant: A ∘ σ = A almost everywhere. The
averages at x and at σ x differ by (g(σⁿx) − g x)/n, whose L¹ norm is at most 2‖g‖₁/n, and
composition with σ preserves L¹ distances. Book, Chapter 14 (I5).
-/
module

public import TetrominoDeposition.Speed.MeanErgodicL1

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace TetrominoDeposition.Speed

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {σ : α → α}

lemma integral_le_three {F f₁ f₂ f₃ : α → ℝ} (hF : Integrable F μ) (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h : ∀ x, F x ≤ f₁ x + f₂ x + f₃ x) :
    ∫ x, F x ∂μ ≤ ∫ x, f₁ x ∂μ + ∫ x, f₂ x ∂μ + ∫ x, f₃ x ∂μ := by
  refine (integral_mono (g := fun x => f₁ x + f₂ x + f₃ x) hF ((h₁.add h₂).add h₃) h).trans_eq ?_
  rw [integral_add (f := fun x => f₁ x + f₂ x) (g := f₃) (h₁.add h₂) h₃,
    integral_add h₁ h₂]

lemma integral_comp_one (hσ : MeasurePreserving σ μ μ) {h : α → ℝ} (hh : Integrable h μ) :
    ∫ x, h (σ x) ∂μ = ∫ x, h x ∂μ := by
  simpa only [Function.iterate_one] using integral_comp_iterate hσ hh 1

/-- The L¹ limit of the Birkhoff averages is invariant under σ. -/
theorem l1_limit_invariant (hσ : MeasurePreserving σ μ μ) {g A : α → ℝ}
    (hg : Integrable g μ) (hA : Integrable A μ)
    (hT : Tendsto (fun n => ∫ x, |birkhoffAverage ℝ σ g n x - A x| ∂μ) atTop (𝓝 0)) :
    (A ∘ σ) =ᵐ[μ] A := by
  have hAσ : Integrable (fun x => A (σ x)) μ := (hσ.integrable_comp hA.aestronglyMeasurable).2 hA
  have hF : Integrable (fun x => |A (σ x) - A x|) μ := (hAσ.sub hA).abs
  have hbound (n : ℕ) : ∫ x, |A (σ x) - A x| ∂μ ≤
      2 * ∫ x, |birkhoffAverage ℝ σ g n x - A x| ∂μ + (n:ℝ)⁻¹ * (2 * ∫ x, |g x| ∂μ) := by
    have hb := integrable_birkhoffAverage (R := ℝ) (n := n) hσ hg
    have hd : Integrable (fun x => |birkhoffAverage ℝ σ g n x - A x|) μ := (hb.sub hA).abs
    have hdσ : Integrable (fun x => |birkhoffAverage ℝ σ g n (σ x) - A (σ x)|) μ :=
      (hσ.integrable_comp hd.aestronglyMeasurable).2 hd
    have hgn := (integrable_comp_iterate hσ hg n).abs
    have h2 : Integrable (fun x => (n:ℝ)⁻¹ * (|g (σ^[n] x)| + |g x|)) μ :=
      (hgn.add hg.abs).const_mul _
    have key := integral_le_three hF hdσ h2 hd fun x => by
      have e := birkhoffAverage_apply_sub_birkhoffAverage (R := ℝ) σ g n x
      rw [smul_eq_mul] at e
      have t1 := abs_sub_le (A (σ x)) (birkhoffAverage ℝ σ g n (σ x)) (A x)
      have t2 := abs_sub_le (birkhoffAverage ℝ σ g n (σ x)) (birkhoffAverage ℝ σ g n x) (A x)
      have t3 : |birkhoffAverage ℝ σ g n (σ x) - birkhoffAverage ℝ σ g n x| ≤
          (n:ℝ)⁻¹ * (|g (σ^[n] x)| + |g x|) := by
        rw [e, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) (inv_nonneg.2 (Nat.cast_nonneg n))
      have t0 := abs_sub_comm (A (σ x)) (birkhoffAverage ℝ σ g n (σ x))
      linarith
    rw [integral_comp_one hσ hd, integral_const_mul, integral_add hgn hg.abs,
      integral_comp_iterate hσ hg.abs n] at key
    linarith
  have hlim : Tendsto (fun n : ℕ => 2 * ∫ x, |birkhoffAverage ℝ σ g n x - A x| ∂μ +
      (n:ℝ)⁻¹ * (2 * ∫ x, |g x| ∂μ)) atTop (𝓝 0) := by
    have := (hT.const_mul 2).add (tendsto_inv_atTop_nhds_zero_nat.mul_const (2 * ∫ x, |g x| ∂μ))
    simpa only [mul_zero, zero_mul, add_zero] using this
  have hD : ∫ x, |A (σ x) - A x| ∂μ = 0 :=
    le_antisymm (ge_of_tendsto' hlim hbound) (integral_nonneg fun x => abs_nonneg _)
  have h0 := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) hF).1 hD
  filter_upwards [h0] with x hx
  simpa [sub_eq_zero] using hx

end TetrominoDeposition.Speed

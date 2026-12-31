/-
Le Chen. Towards L:mix-tilt: the bound for the cells as one variable of
the record, the sum of the factors of the changes of cell, and the mean of the score from the
exponential moment. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.TiltedMeans
import TetrominoDeposition.Mix.TiltedTail
import TetrominoDeposition.Shells.Tilted.SharpList

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix.TiltedMean

open Ages (Diagram)
open Graphical Cell

/-- The factors of the changes of cell have a common bound. -/
lemma weight_total : ∃ W : ℝ, 1 ≤ W ∧ ∀ b : ℝ, 1 ≤ b →
    ∑' j : ℤ, stepWeight b j ≤ ENNReal.ofReal (Real.exp b * W) := by
  obtain ⟨W, hW, h⟩ := Shells.Tilted.weight_sum
  refine ⟨W, hW, fun b hb => ?_⟩
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have h₁ : ∀ j : ℤ, stepWeight b j =
      ENNReal.ofReal (Real.exp b * Real.exp (-(b * |(j:ℝ)|))) := fun j => by
    rw [stepWeight, ← Real.exp_add]
    congr 2
    ring
  simp only [h₁]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h b hb s) (Real.exp_pos b).le)

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

/-- The bound for the cells as one real variable of the record. -/
lemma cell_variable {w c κ t E : ℝ} {M : ℝ≥0∞} (hκ : 0 < κ) (ht : 0 ≤ t) (hE : 0 ≤ E)
    (h : CellBound X w 0 c κ t M) (hM : M ≤ ENNReal.ofReal E) {e : ℝ} (he : 0 ≤ e) (z : ℝ) :
    ∃ G : Counts × Marks → ℝ, Measurable G ∧
      (∀ᵐ ω ∂X.law, ∀ y : ℤ, |(y:ℝ) - z| ≤ c / 2 →
        X.score e t w y ω - t * X.speed 0 ≤ G (slabRecord X e t ω)) ∧
      Integrable (fun ω => Real.exp (κ * G (slabRecord X e t ω))) X.law ∧
      ∫ ω, Real.exp (κ * G (slabRecord X e t ω)) ∂X.law ≤ E := by
  obtain ⟨V, hV, hV₀, hVi, hVb⟩ := h e z he
  have hR := slab_meas X e t
  have hle : ∫⁻ ω, V (slabRecord X e t ω) ∂X.law ≤ ENNReal.ofReal E := hVi.trans hM
  have hfin : ∫⁻ ω, V (slabRecord X e t ω) ∂X.law ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hae : ∀ᵐ ω ∂X.law, V (slabRecord X e t ω) < ∞ := ae_lt_top (hV.comp hR) hfin
  let G : Counts × Marks → ℝ := fun r => Real.log (V r).toReal / κ
  have hG : Measurable G := (Real.measurable_log.comp hV.ennreal_toReal).div_const κ
  have hexp : ∀ᵐ ω ∂X.law, Real.exp (κ * G (slabRecord X e t ω)) =
      (V (slabRecord X e t ω)).toReal := by
    filter_upwards [hae] with ω hω
    simp only [G]
    rw [mul_div_cancel₀ _ hκ.ne', Real.exp_log (ENNReal.toReal_pos (hV₀ _) hω.ne)]
  refine ⟨G, hG, ?_, ?_, ?_⟩
  · filter_upwards [hVb, hae, hexp, TiltedVariance.ready X] with ω h₁ h₂ h₃ hω y hy
    obtain ⟨cs, x, q, hq, e₁⟩ := value_best hω.1 hω.2 he ht w y
    have h₄ := h₁ cs x y q hq hy
    rw [zero_mul, add_zero, ← e₁] at h₄
    have h₅ := (ENNReal.ofReal_le_iff_le_toReal h₂.ne).1 h₄
    rw [← h₃] at h₅
    exact le_of_mul_le_mul_left (Real.exp_le_exp.1 h₅) hκ
  · exact (integrable_toReal_of_lintegral_ne_top (hV.comp hR).aemeasurable hfin).congr
      (hexp.mono fun ω h => h.symm)
  · rw [integral_congr_ae hexp]
    exact (integral_toReal (hV.comp hR).aemeasurable hae).trans_le
      (ENNReal.toReal_le_of_le_ofReal hE hle)

/-- The mean of the score, from an exponential moment of a larger variable. -/
lemma mean_of_moment {t w κ Λ : ℝ} {F : S → ℝ} (hκ : 0 ≤ κ)
    (hF : ∀ᵐ ω ∂X.law, X.score 0 t w 0 ω - t * X.speed 0 ≤ F ω)
    (hi : Integrable (fun ω => Real.exp (κ * F ω)) X.law)
    (h : ∫ ω, Real.exp (κ * F ω) ∂X.law ≤ Real.exp Λ) :
    κ * (X.mean t w - t * X.speed 0) ≤ Λ := by
  have := X.prob
  have hZ := centred_int X t w
  have h₁ : ∫ ω, (κ * (X.score 0 t w 0 ω - t * X.speed 0) + (1 - Λ)) ∂X.law ≤
      ∫ ω, Real.exp (-Λ) * Real.exp (κ * F ω) ∂X.law := by
    refine integral_mono_ae ((hZ.const_mul κ).add (integrable_const _)) (hi.const_mul _) ?_
    filter_upwards [hF] with ω hω
    have h₂ := Real.add_one_le_exp (κ * F ω - Λ)
    have h₃ : Real.exp (κ * F ω - Λ) = Real.exp (-Λ) * Real.exp (κ * F ω) := by
      rw [← Real.exp_add]; congr 1; ring
    have h₄ := mul_le_mul_of_nonneg_left hω hκ
    change _ ≤ Real.exp (-Λ) * Real.exp (κ * F ω)
    rw [← h₃]
    linarith
  have h₂ := integral_add (μ := X.law) (hZ.const_mul κ) (integrable_const (1 - Λ))
  have h₃ : κ * (X.mean t w - t * X.speed 0) + (1 - Λ) ≤ Real.exp (-Λ) * Real.exp Λ := by
    calc _ = ∫ ω, (κ * (X.score 0 t w 0 ω - t * X.speed 0) + (1 - Λ)) ∂X.law := by
          refine Eq.trans ?_ h₂.symm
          rw [integral_const_mul, centred_mean, integral_const, probReal_univ, one_smul]
      _ ≤ _ := h₁
      _ = Real.exp (-Λ) * ∫ ω, Real.exp (κ * F ω) ∂X.law := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h₃
  linarith

end TetrominoDeposition.Mix.TiltedMean

/-
Le Chen. Keep the mass of the invariant event in the fourth moment. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripSiblingsMoments
public import TetrominoDeposition.Cell.StripIntegralAverage
public import TetrominoDeposition.Cell.StripTruncationEnergy

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripSiblings

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {X : Film → Film → Film}
  {D : ℤ → Film → ℝ} {B : ℝ} {L : ℕ}

lemma energy_int (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ)
    (hd : ∀ i, Measurable (D i))
    (hb : ∀ᵐ f ∂ρ, bounds ρ (fun i g => D i (X f g)) B L) (J : Finset ℤ) :
    Integrable (fun f => (∑ i ∈ J, D i f ^ 2)^2) ρ := by
  have h (i : ℤ) : ∀ᵐ f ∂ρ, |D i f| ≤ 4*B :=
    StripIntegral.from_sections hx (hd i) (hb.mono fun _ hf => (hf.1 i).2.1)
  have hm : Measurable (fun f => ∑ i ∈ J, D i f ^ 2) :=
    Finset.measurable_fun_sum _ fun i _ => (hd i).pow_const (2:ℕ)
  refine (MemLp.of_bound (p := 2) hm.aestronglyMeasurable (∑ _i ∈ J, (4*B)^2) ?_).integrable_sq
  filter_upwards [ae_all_iff.mpr h] with f hf
  rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf i) 2

lemma weighted (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ)
    (hd : ∀ i, Measurable (D i))
    (hb : ∀ᵐ f ∂ρ, bounds ρ (fun i g => D i (X f g)) B L)
    {w : Film → ℝ} (hw : Measurable w) (hi : ∀ f g, w (X f g) = w f)
    (J : Finset ℤ) :
    let F := {f | w f = 1}
    let e := fun f => ∑ i ∈ J, D i f ^ 2
    IntegrableOn (fun f => e f ^ 2) F ρ ∧
      (∫ f in F, e f ^ 2 ∂ρ) ≤ 96 * ρ.real F * B^4 := by
  intro F e
  have hF : MeasurableSet F := measurableSet_eq_fun hw measurable_const
  have he : Integrable (fun f => e f ^ 2) ρ := energy_int hx hd hb J
  refine ⟨he.integrableOn,?_⟩
  obtain ⟨hint,heq⟩ := StripTruncation.disintegrate hx (he.indicator hF)
  rw [← integral_indicator hF, ← heq]
  have hC : Integrable (F.indicator fun _ => 96 * B^4) ρ :=
    (integrable_const _).indicator hF
  refine le_trans (integral_mono_ae hint hC ?_) ?_
  · filter_upwards [hb] with f hf
    by_cases h : w f = 1
    · simp only [StripTruncation.fresh,Set.indicator, F, Set.mem_ofPred_eq, hi, h, ite_true]
      exact hf.2 J
    · simp [StripTruncation.fresh,Set.indicator, F, hi, h]
  · rw [integral_indicator hF, setIntegral_const,smul_eq_mul]
    exact le_of_eq (by ring)

end StripSiblings

end TetrominoDeposition.Cell

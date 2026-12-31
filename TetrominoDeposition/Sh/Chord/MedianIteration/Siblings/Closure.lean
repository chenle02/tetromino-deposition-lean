/-
Le Chen. P:sh-chord A4c. Flagged fourth moments and independent child fields. Book, Chapters
14 and 20. Adapted from Cell/StripSiblingsEnergy, StripTruncationEnergy and
StripSiblingsClosure.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Siblings.Insertion
public import TetrominoDeposition.Sh.Chord.MedianIteration.Siblings.Moments

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (ramp_pull)

namespace Marked.Siblings

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {X : Film → Film → Film}
  {D : ℤ → Film → ℝ} {B : ℝ} {L : ℕ}

def fresh (ρ : Measure Film) (X : Film → Film → Film) (F : Film → ℝ) (f : Film) :=
  ∫ g, F (X f g) ∂ρ

lemma disintegrate (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ)
    {F : Film → ℝ} (hf : Integrable F ρ) :
    Integrable (fresh ρ X F) ρ ∧ (∫ f, fresh ρ X F f ∂ρ) = ∫ f, F f ∂ρ := by
  have hi := hx.integrable_comp_of_integrable hf
  exact ⟨hi.integral_prod_left, (integral_prod _ hi).symm.trans
    (ramp_pull hx hf.aemeasurable).integral_eq⟩

lemma energy_int (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ)
    (hd : ∀ i, Measurable (D i))
    (hb : ∀ᵐ f ∂ρ, bounds ρ (fun i g => D i (X f g)) B L) (J : Finset ℤ) :
    Integrable (fun f => (∑ i ∈ J, D i f ^ 2)^2) ρ := by
  have h (i : ℤ) : ∀ᵐ f ∂ρ, |D i f| ≤ 4*B :=
    Single.from_sections hx (hd i) (hb.mono fun _ hf => (hf.1 i).2.1)
  have hm : Measurable (fun f => ∑ i ∈ J, D i f ^ 2) :=
    Finset.measurable_fun_sum _ fun i _ => (hd i).pow_const (2:ℕ)
  refine (MemLp.of_bound (p := 2) hm.aestronglyMeasurable (∑ _i ∈ J, (4*B)^2) ?_).integrable_sq
  filter_upwards [ae_all_iff.mpr h] with f hf
  rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf i) 2

/-- The refresh preserves the flag, so its mass appears in the fourth moment. -/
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
  obtain ⟨hint,heq⟩ := disintegrate hx (he.indicator hF)
  rw [← integral_indicator hF, ← heq]
  have hC : Integrable (F.indicator fun _ => 96 * B^4) ρ :=
    (integrable_const _).indicator hF
  refine le_trans (integral_mono_ae hint hC ?_) ?_
  · filter_upwards [hb] with f hf
    by_cases h : w f = 1
    · simp only [fresh,Set.indicator, F, Set.mem_ofPred_eq, hi, h, ite_true]
      exact hf.2 J
    · simp [fresh,Set.indicator, F, hi, h]
  · rw [integral_indicator hF, setIntegral_const,smul_eq_mul]
    exact le_of_eq (by ring)

end Marked.Siblings

open Marked Marked.Siblings

/-- Simultaneous realization and conditional independence of the marked child fields. -/
theorem markStripSiblings : MarkStripSiblings := by
  intro μ _ ρ _ hc t s l n W L B Φ hs hW hB hΦ h a v Z hv hz X Λ D Y
  have hx (k : Fin n) : MeasurePreserving (uncurry (X k)) (ρ.prod ρ) ρ :=
    refreshChild_mp hc _ _ _
  have hm (k : Fin n) := moments hc (a k) (hv k) hW hB (hz k).1
    ((hz k).2.mono fun _ hf => hf.2) L
  have hd : ∀ k i, Measurable (D k i) := fun k => (hm k).1
  refine ⟨insert_mp X hx,hd,joint hc t hs hW hB hΦ L v Z hv hz,
    independent X hx D hd,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr (fun k => (hm k).2)] with f hf
    have hy (k : Fin n) : bounds Λ (Y f k) B L :=
      pull (hf k) (measurePreserving_eval (fun _ : Fin n => ρ) k)
    exact ⟨fun k => (hy k).1,fun k => (hy k).2⟩
  · intro w hw hi F
    exact ⟨insert_flag X w hi,fun k => weighted (hx k) (hd k) (hm k).2 hw (hi k)⟩

end TetrominoDeposition.Sh.Link

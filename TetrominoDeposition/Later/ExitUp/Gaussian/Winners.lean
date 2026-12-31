/- Le Chen. The maximum of two or three independent samples.
Split the integral according to its unique largest coordinate. -/
module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Later.Crossover.Parts.Gaussian

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}

section
variable {S : Type}

/-- The contribution when the first coordinate beats the other scores. -/
private def winner (f : ℝ → ℝ) (r : S → ℝ) : ℝ × S → ℝ :=
  {p : ℝ × S | r p.2 < p.1}.indicator fun p => f p.1

private lemma winner_simp (f : ℝ → ℝ) (r : S → ℝ) (x : ℝ) (y : S) :
    winner f r (x, y) = if r y < x then f x else 0 := by
  simp [winner, indicator]

omit [IsProbabilityMeasure μ] in
private lemma winner_integrable [MeasurableSpace S] (ν : Measure S) [IsFiniteMeasure ν]
    (hf : Integrable f μ) {r : S → ℝ} (hr : Measurable r) :
    Integrable (winner f r) (μ.prod ν) :=
  (hf.comp_fst ν).indicator (measurableSet_lt (hr.comp measurable_snd) measurable_fst)

private lemma winner_section (μ : Measure ℝ) (f : ℝ → ℝ) (r : S → ℝ) (y : S) :
    (∫ x, winner f r (x, y) ∂μ) = ∫ x in Ioi (r y), f x ∂μ := by
  rw [← integral_indicator measurableSet_Ioi]
  simp only [winner_simp, indicator, mem_Ioi]

private lemma winner_integral [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν] {r : S → ℝ}
    (hi : Integrable (winner f r) (μ.prod ν)) :
    (∫ p, winner f r p ∂μ.prod ν) = ∫ y, ∫ x in Ioi (r y), f x ∂μ ∂ν := by
  rw [integral_prod_symm _ hi]
  simp only [winner_section]

end

lemma tail_integrable (hf : Integrable f μ) :
    Integrable (fun y => ∫ x in Ioi y, f x ∂μ) μ := by
  simpa only [winner_section, id_eq] using
    (winner_integrable μ hf measurable_id).integral_prod_right

variable [NullSingletonClass μ]

private lemma no_tie (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 := by
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr ?_
  refine ae_of_all _ fun x => ?_
  have h : ∀ᵐ y ∂μ, y ∉ ({x} : Set ℝ) := measure_eq_zero_iff_ae_notMem.mp (measure_singleton x)
  exact h.mono fun _ hy => Ne.symm hy

/-- For two samples, the winning coordinate contributes twice the same tail integral. -/
lemma pair_integral (hf : Integrable f μ) :
    (∫ p : ℝ × ℝ, f (max p.1 p.2) ∂μ.prod μ) =
      2 * ∫ y, ∫ x in Ioi y, f x ∂μ ∂μ := by
  have hi := winner_integrable μ hf measurable_id
  have eq : (fun p : ℝ × ℝ => f (max p.1 p.2)) =ᵐ[μ.prod μ]
      winner f id + (winner f id ∘ Prod.swap) := by
    filter_upwards [no_tie μ] with p h
    rcases p with ⟨x, y⟩
    rcases lt_or_gt_of_ne (show x ≠ y from h) with h | h
    · simp [winner_simp, h, h.not_gt, max_eq_right h.le]
    · simp [winner_simp, h, h.not_gt, max_eq_left h.le]
  rw [integral_congr_ae eq, integral_add' hi hi.swap, Function.comp_def, integral_prod_swap,
    winner_integral hi]
  simp only [id_eq, two_mul]

private abbrev Triple := ℝ × ℝ × ℝ

/-- The cyclic permutation (x,y,z) ↦ (y,z,x). -/
private def cycle : Triple ≃ᵐ Triple :=
  MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc

private lemma cycle_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving cycle (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
  (measurePreserving_prodAssoc μ μ μ).comp Measure.measurePreserving_swap

private lemma unique_max (f : ℝ → ℝ) (x y z : ℝ) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    f (max x (max y z)) =
      (if max y z < x then f x else 0) + (if max z x < y then f y else 0) +
        (if max x y < z then f z else 0) := by
  simp only [max_def]
  split_ifs <;> grind

/-- Cyclic symmetry and Fubini reduce the three-sample maximum to the
tail of f at the maximum of the other two samples. -/
lemma triple_integral (hf : Integrable f μ) :
    Integrable (fun p : ℝ × ℝ × ℝ => f (max p.1 (max p.2.1 p.2.2))) (μ.prod (μ.prod μ)) ∧
    (∫ p : ℝ × ℝ × ℝ, f (max p.1 (max p.2.1 p.2.2)) ∂μ.prod (μ.prod μ)) =
      3 * ∫ q : ℝ × ℝ, ∫ x in Ioi (max q.1 q.2), f x ∂μ ∂μ.prod μ := by
  let r := fun q : ℝ × ℝ => max q.1 q.2
  let W := winner f r
  let P := μ.prod (μ.prod μ)
  have h := cycle_preserving μ
  have hW : Integrable W P :=
    winner_integrable _ hf (measurable_fst.max measurable_snd)
  have hW' := h.integrable_comp_of_integrable hW
  have hW'' := h.integrable_comp_of_integrable hW'
  have tie : ∀ᵐ p ∂P, p.2.1 ≠ p.2.2 :=
    (measurePreserving_snd (μ := μ) (ν := μ.prod μ)).quasiMeasurePreserving.ae (no_tie μ)
  have tie' := h.quasiMeasurePreserving.ae tie
  have eq : W + (W ∘ cycle) + ((W ∘ cycle) ∘ cycle) =ᵐ[P]
      (fun p : Triple => f (max p.1 (max p.2.1 p.2.2))) := by
    filter_upwards [tie, tie', h.quasiMeasurePreserving.ae tie'] with p hyz hzx hxy
    rcases p with ⟨x, y, z⟩
    change winner f r (x, y, z) + winner f r (y, z, x) + winner f r (z, x, y) =
      f (max x (max y z))
    rw [winner_simp, winner_simp, winner_simp]
    exact (unique_max f x y z hxy hyz hzx).symm
  refine ⟨((hW.add hW').add hW'').congr eq, ?_⟩
  rw [← integral_congr_ae eq, integral_add' (hW.add hW') hW'', integral_add' hW hW']
  have e₁ : (∫ p, (W ∘ cycle) p ∂P) = ∫ p, W p ∂P := h.integral_comp' W
  have e₂ : (∫ p, ((W ∘ cycle) ∘ cycle) p ∂P) = ∫ p, (W ∘ cycle) p ∂P :=
    h.integral_comp' (W ∘ cycle)
  rw [e₂, e₁, show (∫ p, W p ∂P) = ∫ q, ∫ x in Ioi (r q), f x ∂μ ∂μ.prod μ from
    winner_integral hW]
  unfold r
  ring

end TetrominoDeposition.Later.Crossover.Parts.Gaussian

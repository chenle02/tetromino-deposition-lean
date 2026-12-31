module

public import TetrominoDeposition.Ordered.Rearrange
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {O X F A : Type*} [MeasurableSpace O] [MeasurableSpace X]
  [MeasurableSpace F] [MeasurableSpace A] {τ : Measure O} {Q : Measure X}
  {ν : Measure F} {ρ : Measure A} {m b : ℕ} {ε η M q C θ c S D R : ℝ}

variable {l r : Experiment (O × X)} [IsProbabilityMeasure τ] [IsProbabilityMeasure Q]
  {T : Tests (Joint O X) m}

lemma Experiment.Bounds.sum_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : Experiment Ω}
    (h : e.Bounds P c M S D R) : Integrable e.sum P := h.x_int.add h.y_int

lemma Experiment.Bounds.sum_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : Experiment Ω}
    (h : e.Bounds P c M S D R) (hc : 0 ≤ c) :
    0 ≤ e.bulkX P c ∧ 0 ≤ e.bulkY P c ∧ 0 ≤ e.fullX ∧ 0 ≤ e.fullY ∧
    0 ≤ c * (∫ z, e.sum z ∂P) ∧ c * (∫ z, e.sum z ∂P) ≤ S := by
  have hx : 0 ≤ e.bulkX P c :=
    mul_nonneg hc (integral_nonneg_of_ae (h.range.mono fun _ hz => hz.1))
  have hy : 0 ≤ e.bulkY P c :=
    mul_nonneg hc (integral_nonneg_of_ae (h.range.mono fun _ hz => hz.2.1))
  refine ⟨hx, hy, hx.trans h.x_loss, hy.trans h.y_loss, ?_⟩
  unfold Experiment.sum
  rw [integral_add h.x_int h.y_int, mul_add]
  exact ⟨add_nonneg hx hy, (add_le_add h.x_loss h.y_loss).trans h.total⟩

lemma paired_bounds (hl : l.Bounds (τ.prod Q) c M S D R)
    (hr : r.Bounds (τ.prod Q) c M S D R) (hc : 0 ≤ c) :
    let P := jointLaw τ Q
    let w := paired l r
    (∀ᵐ z ∂P, ∀ k, 0 ≤ (w z k).1 ∧ 0 ≤ (w z k).2) ∧
    (∀ᵐ z ∂P, mass w z ≤ M^2) ∧ Measurable (mass w) ∧ Integrable (mass w) P ∧
    c^2 * (∫ z, mass w z ∂P) ≤ S^2 := by
  have hp := separate_ae hl.range hr.range
  have h := separate hl.sum_int hr.sum_int
  refine ⟨?_, ?_, ?_, h.1, ?_⟩
  · filter_upwards [hp] with z hz
    rintro (_|_)
    · exact ⟨hz.1.1, hz.1.2.1⟩
    · exact ⟨hz.2.1, hz.2.2.1⟩
  · filter_upwards [hp] with z hz
    rw [mass_paired, sq]
    have hr0 : 0 ≤ r.sum (rearrange z).2 := add_nonneg hz.2.1 hz.2.2.1
    exact mul_le_mul hz.1.2.2 hz.2.2.2 hr0 (hr0.trans hz.2.2.2)
  · have hm := (pair_law τ Q).measurable
    exact ((hl.x_meas.add hl.y_meas).comp hm.fst).mul ((hr.x_meas.add hr.y_meas).comp hm.snd)
  · have ha := (hl.sum_bounds hc).2.2.2.2
    have hb := (hr.sum_bounds hc).2.2.2.2
    simp only [mass_paired, h.2, sq]
    rw [mul_mul_mul_comm]
    exact mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)

lemma signed_pair (hl : l.Bounds (τ.prod Q) c M S D R) (hr : r.Bounds (τ.prod Q) c M S D R) :
    Integrable (signed (paired l r)) (jointLaw τ Q) ∧
    l.bulkX (τ.prod Q) c * r.bulkY (τ.prod Q) c - l.bulkY (τ.prod Q) c * r.bulkX (τ.prod Q) c =
      c^2 * ∫ z, signed (paired l r) z ∂jointLaw τ Q := by
  have hx := separate hl.x_int hr.y_int
  have hy := separate hl.y_int hr.x_int
  refine ⟨hx.1.sub hy.1, ?_⟩
  simp only [signed, paired, Bool.false_eq_true, ite_false, ite_true,
    integral_sub hx.1 hy.1, hx.2, hy.2, Experiment.bulkX, Experiment.bulkY]
  ring

end TetrominoDeposition.Ordered

module

public import TetrominoDeposition.Ordered.Law
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
  {P : Measure Ω} {ν : Measure F} {w : Weights Ω} {r s : Radius Ω F}

variable {rs : List (Radius Ω F)}

omit [MeasurableSpace Ω] in
lemma signed_flip {ω ω' : Ω} (h : ∀ k, w ω' k = w ω (!k)) :
    signed w ω' = - signed w ω := by
  simp only [signed, h, Bool.not_false, Bool.not_true, neg_sub]
  rw [mul_comm (w ω true).1, mul_comm (w ω true).2]

omit [MeasurableSpace Ω] in
lemma signed_abs {ω : Ω} (h : ∀ k, 0 ≤ (w ω k).1 ∧ 0 ≤ (w ω k).2) :
    |signed w ω| ≤ mass w ω := by
  obtain ⟨hx, hy⟩ := h false
  obtain ⟨hu, hv⟩ := h true
  unfold signed mass
  rw [add_mul, mul_add, mul_add]
  exact abs_le.mpr (by constructor <;>
    linarith [mul_nonneg hx hu, mul_nonneg hx hv, mul_nonneg hy hu, mul_nonneg hy hv])

/-- Negation on success suffices even when the transformation is the identity on failure. -/
lemma cancel_on {T : Ω → Ω} {D : Ω → ℝ} {E : Set Ω}
    (hE : MeasurableSet E) (hT : Involutive T) (hP : MeasurePreserving T P P)
    (hs : ∀ ω, T ω ∈ E ↔ ω ∈ E) (ha : ∀ᵐ ω ∂P, ω ∈ E → D (T ω) = -D ω) :
    (∫ ω in E, D ω ∂P) = 0 := by
  have hemb : MeasurableEmbedding T := MeasurableEmbedding.of_measurable_inverse
    hP.measurable (by rw [hT.surjective.range_eq]; exact MeasurableSet.univ) hP.measurable hT
  have eq : (fun ω => E.indicator D (T ω)) =ᵐ[P] (fun ω => -E.indicator D ω) := by
    filter_upwards [ha] with ω hw
    by_cases h : ω ∈ E
    · rw [indicator_of_mem ((hs ω).mpr h), indicator_of_mem h, hw h]
    · rw [indicator_of_notMem (mt (hs ω).mp h), indicator_of_notMem h, neg_zero]
  have hi := integral_congr_ae eq
  rw [hP.integral_comp hemb, integral_neg, integral_indicator hE] at hi
  linarith

lemma cancel_stopped [IsProbabilityMeasure ν] (h : ∀ r ∈ rs, FixedLaws P ν w r)
    (hn : rs.Pairwise Nested) : (∫ ω in stopped ν rs, signed w ω ∂P) = 0 := by
  apply cancel_on (stopped_meas h) (exchange_twice h hn) (exchange_law h hn)
  · intro ω
    simp only [stopped, mem_ofPred_eq, first_exchange h hn]
  · filter_upwards [exchange_weights h] with ω hw
    exact fun hs => signed_flip (hw hs)

lemma failure_bound {E : Set Ω} (he : MeasurableSet E)
    (h : ∀ᵐ ω ∂P, ∀ k, 0 ≤ (w ω k).1 ∧ 0 ≤ (w ω k).2)
    (hd : Integrable (signed w) P) (hm : Integrable (mass w) P)
    (hc : (∫ ω in E, signed w ω ∂P) = 0) :
    |∫ ω, signed w ω ∂P| ≤ ∫ ω in Eᶜ, mass w ω ∂P := by
  rw [← integral_add_compl he hd, hc, zero_add]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae hd.integrableOn.abs hm.integrableOn
  exact (ae_restrict_of_ae h).mono fun _ hw => signed_abs hw

end TetrominoDeposition.Ordered

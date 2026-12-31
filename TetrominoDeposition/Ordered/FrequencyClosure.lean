module

public import TetrominoDeposition.Ordered.Budget
public import TetrominoDeposition.Ordered.Remainder

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω O X : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace X]
  {m : ℕ} {τ : Measure O} {Q : Measure X} {ε η : ℝ}

lemma weighted_cost {P : Measure Ω} [IsProbabilityMeasure P] {w : Weights Ω} {M : ℝ}
    {E V : Set Ω} (he : MeasurableSet E)
    (hw : ∀ᵐ x ∂P, ∀ k, 0 ≤ (w x k).1 ∧ 0 ≤ (w x k).2)
    (hi : Integrable (mass w) P) (hb : ∀ᵐ x ∂P, mass w x ≤ M) :
    (weighted P w).real (V \ E)ᶜ ≤ (weighted P w).real Vᶜ + M * P.real E := by
  let _ : IsFiniteMeasure (weighted P w) := isFiniteMeasure_withDensity_ofReal hi.2
  rw [sdiff_eq, compl_inter, compl_compl]
  refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
  rw [weighted_real he hw hi]
  exact (integral_mono_ae hi.integrableOn (integrable_const M)
    (ae_restrict_of_ae hb)).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])

/-- Conditional frequency reduction at jointly sampled cuts. -/
theorem conditionalFrequency : ConditionalFrequency := by
  intro m b hb hm
  obtain ⟨hj, hl, idx, hid, hs, hin⟩ := slots hb hm
  refine ⟨hj, idx, hid, hs, ?_⟩
  intro O X F A _ _ _ τ Q ρ _ _ T ε η M q w B d hε he hM h hw hi hc ha
  refine ⟨T.V \ T.discard, h.regular.diff h.discard_meas, sdiff_subset, ?_, ?_⟩
  · exact (weighted_cost h.discard_meas hw hi hc).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.discard_bound hε he) hM))
  · intro x hx
    exact h.budget hx.1 hx.2 hl hin
      (fun j k => x ∈ (d j k).candidate ρ q (B.atRadius j k)) (ha x hx.1)

end TetrominoDeposition.Ordered

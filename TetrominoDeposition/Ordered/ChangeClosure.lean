module

public import TetrominoDeposition.Ordered.Preserve
public import TetrominoDeposition.Ordered.Candidate
public import TetrominoDeposition.Ordered.Marginals
public import TetrominoDeposition.Ordered.Weigh
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F A : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace A]
  {J b : ℕ} {ρ : Measure A}
  {P m : Measure Ω} {ν : Measure F} {w : Weights Ω} {B : Blocks Ω F J b}
  {U : Set Ω} {C q θ : ℝ}

variable {d : Fin J → Fin b → Attempt Ω A} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

lemma AttemptFamily.change (h : AttemptFamily P ν ρ w B d U C q)
    [IsFiniteMeasure (weighted P w)] (hq : 0 < q) (hm : Measurable (mass w))
    (j : Fin J) (k : Fin b) :
    ∃ π, Change (weighted P w) ν B U (C/q) j k π := by
  have hf := h.fixed j k
  have hd := h.local_laws j k
  have hl := h.typical.inter (h.trial_meas j k)
  have hlo : ∀ x ∈ U ∩ B.trial j k, ENNReal.ofReal q ≤
      chance ρ ((d j k).pass ν (B.atRadius j k)) x := by
    rw [h.trial]
    exact fun x hx => hx.2.2.2
  obtain ⟨μ, hlμ, huμ, heμ⟩ := success_marginals
    (V := fun x y => mass w x = mass w y ∧ y ∈ good ν (B.atRadius j k) ∧ history B ν j x y)
    hd.output_meas (hd.pass_meas hf)
    hl hlo hd.density (h.success j k)
      ((measurableSet_eq_fun (hm.comp measurable_fst) (hm.comp measurable_snd)).inter
        ((hf.good_meas.preimage measurable_snd).inter (h.history_meas j)))
  obtain ⟨π, hπ, hac, h₁, h₂⟩ := weigh_pairs hl hq hm hlμ huμ
    (heμ.mono fun _ hx => hx.1)
  exact ⟨π, hπ, h₁, h₂, hac.ae_le (heμ.mono fun _ hx => hx.2.1),
    hac.ae_le (heμ.mono fun _ hx => hx.2.2)⟩

/-- Conditional construction of the laws used for weighted selection. -/
theorem conditionalChanges : ConditionalChanges := by
  intro Ω F A _ _ _ P ν ρ _ _ _ w J b B d U C q _ hq hm hi h
  let _ : IsFiniteMeasure (weighted P w) := isFiniteMeasure_withDensity_ofReal hi.2
  refine ⟨fun j k => (h.local_laws j k).guard_bound hq, h.fixed, h.nested, h.trial_meas,
    h.typical, ?_, h.change hq hm⟩
  intro x hx
  apply le_trans _ (h.budget x hx)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun k _ => ?_) (by norm_num)
  unfold Blocks.miss
  rw [h.trial]
  split
  · split <;> simp
  · rename_i ht
    rw [ite_eq_right (fun hc => ht ((h.local_laws j k).passing hq hx hc))]

end TetrominoDeposition.Ordered

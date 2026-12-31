/-
Le Chen. Fourth moments and integrability of the flat and stationary tests. G03, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.MixedTransferClosure.Offers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Gaussian.Transfer

open Graphical Cell

variable {m : ℕ} {K : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → Profile ℝ}

/-- One fourth moment at the given size, with a constant on the
expectation. The field only needs to be measurable up to a null set. -/
structure Fourth (P : Measure Ω) (X : Ω → Profile ℝ) (m : ℕ) (K : ℝ) : Prop where
  ae : AEMeasurable X P
  finite : Integrable (fun ω => oscillation m 0 (X ω) ^ 4) P
  bound : (∫ ω, oscillation m 0 (X ω) ^ 4 ∂P) ≤ K * (m : ℝ)^2

lemma Fourth.pull {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {U : Ω' → Ω}
    (h : Fourth P X m K) (hu : HasLaw U P Q) : Fourth Q (X ∘ U) m K := by
  have h' : AEMeasurable (X ∘ U) Q := by
    have ha := h.ae
    rw [← hu.map_eq] at ha
    exact ha.comp_aemeasurable hu.aemeasurable
  exact ⟨h', hu.integrable_comp h.finite, (hu.integral_comp
    h.finite.aestronglyMeasurable).trans_le h.bound⟩

lemma fourth_profile {σ : Law} (h : ProfileInput σ) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 1 ≤ m → Fourth σ id m K := by
  obtain ⟨_, K, _, hK, hm⟩ := h.2.2.2
  exact ⟨K, hK, fun n hn =>
    ⟨aemeasurable_id, ((hm n hn).2 0).1, ((hm n hn).2 0).2⟩⟩

lemma Test.coarse (a : Test m) (X : Profile ℝ) :
    |a.prod X| ≤ 1 + oscillation m 0 X ^ 4 := by
  refine (a.prod_bound X).trans ?_
  nlinarith only [sq_nonneg (oscillation m 0 X ^ 2 - 1), sq_nonneg (oscillation m 0 X)]

lemma Test.integrable [IsProbabilityMeasure P] (a : Test m) (h : Fourth P X m K) :
    Integrable (fun ω => a.prod (X ω)) P := by
  refine ((integrable_const (1 : ℝ)).add h.finite).mono'
    (a.measurable_prod.comp_aemeasurable h.ae).aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]
    exact a.coarse (X ω)

lemma Test.small [IsProbabilityMeasure P] (a : Test m) (h : Fourth P X m K) :
    |∫ ω, a.prod (X ω) ∂P| ≤ 1 + K * (m : ℝ)^2 := by
  refine abs_integral_le_integral_abs.trans ?_
  have hi : Integrable (fun ω => 1 + oscillation m 0 (X ω) ^ 4) P :=
    (integrable_const (1 : ℝ)).add h.finite
  refine (integral_mono (a.integrable h).abs hi (fun ω => a.coarse (X ω))).trans ?_
  rw [integral_add (integrable_const _) h.finite, integral_const, probReal_univ, one_smul]
  exact add_le_add le_rfl h.bound

end TetrominoDeposition.Gaussian.Transfer

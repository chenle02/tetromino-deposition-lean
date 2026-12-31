/-
Le Chen. Fresh coins: enlarge the clock space by an independent sequence of uniform variables,
and transfer statements about the two profiles back. Book, Chapter 15 ("fresh independent
coins on successive intervals, independent of the clocks and of P").
-/
module

public import TetrominoDeposition.Cell.PriorityExtend
public import TetrominoDeposition.Cell.TwoProfiles.Means
public import Mathlib.Probability.ProductMeasure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell Endgame

/-- The uniform law on [0,1], as in `Ring.Join.Directions`. -/
abbrev coinLaw : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

instance coinLaw_prob : IsProbabilityMeasure coinLaw :=
  ⟨by simp [coinLaw, Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]⟩

/-- A sequence of independent uniform coins. -/
abbrev coins : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => coinLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

/-- The clocks are still marked clocks on the enlarged space. -/
lemma extend_clocks (hm : MarkedClocks α P N M) :
    MarkedClocks α (P.prod coins) (N ∘ Prod.fst) (M ∘ Prod.fst) :=
  pull_marked hm measurePreserving_fst

lemma coin_law (k : ℕ) : HasLaw (fun p : Ω × (ℕ → ℝ) => p.2 k) coinLaw (P.prod coins) :=
  ((eval_preserving coinLaw k).comp measurePreserving_snd).hasLaw

lemma coins_iIndep : iIndepFun (fun k (p : Ω × (ℕ → ℝ)) => p.2 k) (P.prod coins) :=
  pull_indep measurePreserving_snd (fun k => measurable_pi_apply k)
    (iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id))

lemma coins_indep_clocks (hm : MarkedClocks α P N M) :
    IndepFun (fun p : Ω × (ℕ → ℝ) => (N p.1, M p.1)) (fun p => p.2) (P.prod coins) :=
  indepFun_prod (hm.1.1.prodMk hm.2.1) measurable_id

omit [IsProbabilityMeasure P] in
/-- Transfer along a measure-preserving map of the clock space: integrals and
integrability on clocks × profiles agree. Reusable for any statement that
depends on the clock point only through q. -/
lemma prod_transfer {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {q : S → Ω} (hq : MeasurePreserving q Q P) (σ : Measure (Profile ℝ))
    [IsProbabilityMeasure σ] {f : Ω × Profile ℝ → ℝ} (hf : Measurable f) :
    (Integrable (fun p : S × Profile ℝ => f (q p.1, p.2)) (Q.prod σ) ↔
      Integrable f (P.prod σ)) ∧
    (∫ p, f (q p.1, p.2) ∂Q.prod σ) = ∫ p, f p ∂P.prod σ := by
  have hm : MeasurePreserving (Prod.map q id) (Q.prod σ) (P.prod σ) :=
    hq.prod (MeasurePreserving.id σ)
  refine ⟨hm.integrable_comp hf.aestronglyMeasurable, ?_⟩
  have h := integral_map (μ := Q.prod σ) hm.measurable.aemeasurable (f := f)
    (by rw [hm.map_eq]; exact hf.aestronglyMeasurable)
  rw [hm.map_eq] at h
  exact h.symm

end TetrominoDeposition.Cell.TwoProfiles

/-
Le Chen. A mean bound at an independent random index. Book, Chapter 17.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring

/-- Sum over the count fibres. The bound on their integrals also proves
integrability of the random cost, with no uniform pathwise bound. -/
lemma independent_index_cost {S : Type*} [MeasurableSpace S] {P : Measure S}
    (W : ℕ → S → ℝ) (M : ℕ → ℝ) {N : S → ℕ}
    (hi : ∀ k, Integrable (W k) P) (hp : ∀ k ω, 0 ≤ W k ω) (hm : Measurable N)
    (ind : ∀ k, IndepFun N (W k) P) (hb : ∀ k, (∫ ω, W k ω ∂P) ≤ M k)
    (hc : Integrable (M ∘ N) P) :
    Integrable (fun ω => W (N ω) ω) P ∧
      (∫ ω, W (N ω) ω ∂P) ≤ ∫ ω, M (N ω) ∂P := by
  let s (k : ℕ) := N ⁻¹' {k}
  let X (ω : S) := W (N ω) ω
  have hs (k : ℕ) : MeasurableSet (s k) := hm (measurableSet_singleton k)
  have hdis : Pairwise (fun i j => Disjoint (s i) (s j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi' hj'
    change N ω = i at hi'
    change N ω = j at hj'
    exact hij (hi'.symm.trans hj')
  have hall : (⋃ k, s k) = univ :=
    eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨N ω, rfl⟩
  have hsum (F : S → ℝ) (hF : Integrable F P) :
      HasSum (fun k => ∫ ω in s k, F ω ∂P) (∫ ω, F ω ∂P) := by
    simpa only [hall, setIntegral_univ] using
      hasSum_integral_iUnion hs hdis hF.integrableOn
  have heq (k : ℕ) : EqOn X (W k) (s k) := by
    intro ω hω
    change N ω = k at hω
    change W (N ω) ω = W k ω
    rw [hω]
  have hmon (k : ℕ) :
      (∫ ω in s k, X ω ∂P) ≤ ∫ ω in s k, (M ∘ N) ω ∂P := by
    have hind : Indep (MeasurableSpace.comap N inferInstance)
        (MeasurableSpace.comap (W k) inferInstance) P := ind k
    have hsk : MeasurableSet[MeasurableSpace.comap N inferInstance] (s k) :=
      (comap_measurable N) (measurableSet_singleton k)
    have hk : (∫ ω in s k, W k ω ∂P) = P.real (s k) * ∫ ω, W k ω ∂P :=
      hind.setIntegral_eq_mul (f := id) hm.comap_le (hi k).aemeasurable hsk
        measurable_id.aestronglyMeasurable
    have heqM : EqOn (M ∘ N) (fun _ => M k) (s k) :=
      fun ω hω => congrArg M (show N ω = k from hω)
    rw [setIntegral_congr_fun (hs k) (heq k), hk, setIntegral_congr_fun (hs k) heqM,
      setIntegral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hb k) measureReal_nonneg
  have hx (ω : S) : 0 ≤ X ω := hp _ _
  have ha : Summable (fun k => ∫ ω in s k, X ω ∂P) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg hx) hmon (hsum _ hc).summable
  have hX : Integrable X P := by
    have hnorm (ω : S) : ‖X ω‖ = X ω := (Real.norm_eq_abs _).trans (abs_of_nonneg (hx ω))
    have hsn : Summable (fun k => ∫ ω in s k, ‖X ω‖ ∂P) := by
      simpa only [hnorm] using ha
    have hsk (k : ℕ) : IntegrableOn X (s k) P :=
      (integrableOn_congr_fun (heq k) (hs k)).mpr (hi k).integrableOn
    simpa only [hall, integrableOn_univ] using
      integrableOn_iUnion_of_summable_integral_norm hsk hsn
  exact ⟨hX, hasSum_le hmon (hsum _ hX) (hsum _ hc)⟩

end TetrominoDeposition.Ring

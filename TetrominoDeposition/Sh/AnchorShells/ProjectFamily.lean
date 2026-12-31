/-
Le Chen. Square IV.2. Return a measurable family of failures on the prescribed pair of clock
spaces. A single auxiliary sample serves the whole exponential moment, even when different
tests use different boxes. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Projection

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorShell

variable {X Y W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]

/-- The deterministic success condition need not be measurable.
Use a measurable null superset for the support conditions, then
integrate over the auxiliary variable before taking the moment. -/
theorem project_family (P : Measure X) [IsProbabilityMeasure P]
    (Q : Measure Y) [IsProbabilityMeasure Q] {μ : Measure W} {f : X × Y → W}
    (hf : MeasurePreserving f (P.prod Q) μ) {F : ℕ → Set W} (hm : ∀ j, MeasurableSet (F j))
    {A : ℝ} (ha : 0 ≤ A) (R : Finset ℕ)
    (bound : (∫⁻ w, failureExp A R F w ∂μ) ≤ ENNReal.ofReal (Real.exp R.card))
    (B : ℕ → X → Prop)
    (run : ∀ j, ∀ᵐ w ∂P.prod Q, f w ∉ F j → B j w.1) :
    ∃ E : ℕ → Set X, (∀ j, MeasurableSet (E j)) ∧
      (∫⁻ x, failureExp A R E x ∂P) ≤ ENNReal.ofReal (Real.exp R.card) ∧
      ∀ j x, x ∉ E j → B j x := by
  obtain ⟨D,hD,md,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp (ae_all_iff.mpr run))
  let T := fun j => (f ⁻¹' F j) ∪ D
  have mt (j : ℕ) : MeasurableSet (T j) := (hf.measurable (hm j)).union md
  have ho : ∀ᵐ w ∂P.prod Q, w ∉ D := by simpa [ae_iff] using hz
  refine ⟨fun j => unavoidable Q (T j),fun j => unavoidable_meas Q (mt j),?_,?_⟩
  · apply (unavoidable_moment P Q ha (R := R) (E := T) (fun j _ => mt j)).trans
    have hlim : (∫⁻ w, failureExp A R (fun j => f ⁻¹' F j) w ∂P.prod Q) ≤
        ENNReal.ofReal (Real.exp R.card) := by
      rw [← hf.lintegral_comp (failureExp_meas A R (fun j _ => hm j))] at bound
      exact bound
    apply le_trans _ hlim
    apply failureExp_mono_ae _ ha
    intro j _
    filter_upwards [ho] with w hw
    exact fun ht => ht.resolve_right hw
  · intro j x hx
    obtain ⟨y,hy⟩ := avoids hx
    have hg : ∀ k, f (x,y) ∉ F k → B k x :=
      Classical.byContradiction fun he => hy (.inr (hD he))
    exact hg j fun he => hy (.inl he)

end TetrominoDeposition.Sh.AnchorShell

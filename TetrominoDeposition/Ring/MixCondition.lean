/-
Le Chen. Conditioning the height on the independent launch count. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.ClockRateTarget
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Ring

/-- Given the count, average only the independent input. Localizing on the
count fibres avoids any division by their probabilities. -/
lemma mix_condition {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ} {X : Ω → E} {f : ℕ → E → ℝ}
    (hm : Measurable N) (hx : Measurable X) (hd : IndepFun N X P)
    (hf : ∀ n, Measurable (f n)) (hi : Integrable (fun ω => f (N ω) (X ω)) P)
    (hi' : ∀ n, Integrable (fun ω => f n (X ω)) P) :
    P[fun ω => f (N ω) (X ω) | MeasurableSpace.comap N inferInstance] =ᵐ[P]
      fun ω => ∫ x, f (N ω) (X x) ∂P := by
  let M := MeasurableSpace.comap N inferInstance
  let F (ω : Ω) := f (N ω) (X ω)
  let G (n : ℕ) (ω : Ω) := f n (X ω)
  have hF : Integrable F P := hi
  have hG (n : ℕ) : Integrable (G n) P := hi' n
  have fixed (n : ℕ) : P[G n | M] =ᵐ[P] fun _ => ∫ x, G n x ∂P := by
    have hind : Indep M (MeasurableSpace.comap X inferInstance) P := hd
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm.comap_le
      (g := fun _ => ∫ x, G n x ∂P) (hG n)
      (fun _ _ hs => integrableOn_const hs.ne) ?_
      stronglyMeasurable_const.aestronglyMeasurable).symm
    intro s hs _
    rw [setIntegral_const]
    exact (hind.setIntegral_eq_smul hm.comap_le hx.aemeasurable hs
      (hf n).aestronglyMeasurable).symm
  have on_count (n : ℕ) : ∀ᵐ ω ∂P, N ω = n → (P[F | M]) ω = ∫ x, G n x ∂P := by
    let s := N ⁻¹' {n}
    have hs : MeasurableSet[M] s := (comap_measurable N) (measurableSet_singleton n)
    have he : s.indicator F = s.indicator (G n) := by
      apply Set.indicator_congr
      intro ω hω
      change N ω = n at hω
      change f (N ω) (X ω) = f n (X ω)
      rw [hω]
    have hloc : s.indicator (P[F | M]) =ᵐ[P] s.indicator (P[G n | M]) := by
      refine (condExp_indicator hF hs).symm.trans ?_
      rw [he]
      exact condExp_indicator (hG n) hs
    filter_upwards [hloc, fixed n] with ω hω hn hN
    have hw : ω ∈ s := hN
    rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw] at hω
    exact hω.trans hn
  filter_upwards [ae_all_iff.mpr on_count] with ω hω
  exact hω (N ω) rfl

end TetrominoDeposition.Ring

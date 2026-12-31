/-
Le Chen. The pairing of L:goe-step as an integral over the shift and over the three kernels:
the level is integrated first. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Nested
public import TetrominoDeposition.Goe.Jump.Short

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Goe.Jump

/-- The law of the shift. -/
def shiftLaw (j : ℕ) : Measure ℝ := (j : ℝ≥0∞) • volume.restrict (Icc (0 : ℝ) (1 / j))

variable {Ω₁ Ω₂ Ω S : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω]
  [MeasurableSpace S] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {P : Measure Ω} {Q : Measure S}
  [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {K₁ : ℝ → Ω₁ → ℝ → ℝ → ℝ} {K₂ : ℝ → Ω₂ → ℝ → ℝ → ℝ}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ}

/-- The variables in the order shift, kernels and input, level. -/
def sort (q : (ℝ × ℝ) × (Ω₁ × Ω × Ω₂) × S) : (ℝ × ((Ω₁ × Ω) × (Ω₂ × S))) × ℝ :=
  ((q.1.2, ((q.2.1.1, q.2.1.2.1), (q.2.1.2.2, q.2.2))), q.1.1)

lemma sort_mp (j : ℕ) [IsProbabilityMeasure (shiftLaw j)] :
    MeasurePreserving (sort (Ω₁ := Ω₁) (Ω₂ := Ω₂) (Ω := Ω) (S := S)) (testMeasure P₁ P P₂ Q j)
      (((shiftLaw j).prod ((P₁.prod P).prod (P₂.prod Q))).prod volume) := by
  have a : MeasurePreserving (fun p : (Ω₁ × Ω × Ω₂) × S =>
      (((p.1.1, p.1.2.1), (p.1.2.2, p.2)) : (Ω₁ × Ω) × (Ω₂ × S)))
      ((P₁.prod (P.prod P₂)).prod Q) ((P₁.prod P).prod (P₂.prod Q)) :=
    (measurePreserving_prodAssoc (P₁.prod P) P₂ Q).comp
      (((measurePreserving_prodAssoc P₁ P P₂).symm MeasurableEquiv.prodAssoc).prod
        (MeasurePreserving.id Q))
  have b : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (volume.prod (shiftLaw j))
      ((shiftLaw j).prod volume) := Measure.measurePreserving_swap
  have c := (measurePreserving_prodAssoc (shiftLaw j) volume ((P₁.prod P).prod (P₂.prod Q))).comp
    (b.prod a)
  have d := ((MeasurePreserving.id (shiftLaw j)).prod
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (P₁.prod P).prod (P₂.prod Q)))).comp c
  exact ((measurePreserving_prodAssoc (shiftLaw j) ((P₁.prod P).prod (P₂.prod Q))
    volume).symm MeasurableEquiv.prodAssoc).comp d

/-- **The pairing.** -/
theorem unfold_test (hB : TwoSidedMotion Q B) (ev₁ : ShortEvolution P₁ K₁ Q B)
    (ev : ShortEvolution P K Q B) (ev₂ : ShortEvolution P₂ K₂ Q B) {τ h s : ℝ} (t0 : 0 < τ)
    (t1 : τ ≤ 1) (h0 : 0 < h) (h1 : h ≤ 1) (s0 : 0 < s) (s1 : s ≤ 1) {ψ : ℝ → ℝ} {m : ℕ}
    {φ : (Fin m → ℝ) → ℝ} {C : ℝ} (cψ : Continuous ψ) (cφ : Continuous φ)
    (I : ∀ (a : ℝ) (v : Fin m → ℝ), Integrable fun ζ : ℝ => φ (fun i => ζ + v i) * ψ (ζ + a))
    (bd : ∀ (a : ℝ) (v : Fin m → ℝ), ∫ ζ : ℝ, |φ (fun i => ζ + v i) * ψ (ζ + a)| ≤ C)
    (x : Fin m → ℚ) {j : ℕ} (hj : 1 ≤ j) :
    Integrable (testProduct K₁ K K₂ B ψ φ x s h τ) (testMeasure P₁ P P₂ Q j) ∧
      Integrable (fun δ => ∫ z : (Ω₁ × Ω) × (Ω₂ × S), pairing ψ φ (last (kerQ (K₁ τ z.1.1))
        (kerQ (K h z.1.2)) (kerQ (K₂ s z.2.1)) (pathQ (B z.2.2))) (fun i => B z.2.2 (x i + δ))
          ∂(P₁.prod P).prod (P₂.prod Q)) (shiftLaw j) ∧
      ∫ q, testProduct K₁ K K₂ B ψ φ x s h τ q ∂testMeasure P₁ P P₂ Q j =
        ∫ δ, ∫ z : (Ω₁ × Ω) × (Ω₂ × S), pairing ψ φ (last (kerQ (K₁ τ z.1.1)) (kerQ (K h z.1.2))
          (kerQ (K₂ s z.2.1)) (pathQ (B z.2.2))) (fun i => B z.2.2 (x i + δ))
          ∂(P₁.prod P).prod (P₂.prod Q) ∂shiftLaw j := by
  have := shift_prob hj
  have pj : IsProbabilityMeasure (shiftLaw j) := this
  have mp := sort_mp (P₁ := P₁) (P := P) (P₂ := P₂) (Q := Q) j
  have m₁ : Measurable fun ω => kerQ (K₁ τ ω) := kerQ_meas.comp (ev₁.kernel.measurable τ t0 t1)
  have mm : Measurable fun ω => kerQ (K h ω) := kerQ_meas.comp (ev.kernel.measurable h h0 h1)
  have m₂ : Measurable fun ω => kerQ (K₂ s ω) := kerQ_meas.comp (ev₂.kernel.measurable s s0 s1)
  have mB : Measurable fun σ => pathQ (B σ) := pathQ_meas.comp hB.measurable
  let A : (Ω₁ × Ω) × (Ω₂ × S) → ℝ := fun z => last (kerQ (K₁ τ z.1.1)) (kerQ (K h z.1.2))
    (kerQ (K₂ s z.2.1)) (pathQ (B z.2.2))
  have mA : Measurable A := (measurable_pi_apply 0).comp (act_comp
    (m₁.comp (measurable_fst.comp measurable_fst)) (act_comp
      (mm.comp (measurable_snd.comp measurable_fst)) (act_comp
        (m₂.comp (measurable_fst.comp measurable_snd))
        (mB.comp (measurable_snd.comp measurable_snd)) _ _) _ _) _ _)
  have mV (i) : Measurable fun p : ℝ × ((Ω₁ × Ω) × (Ω₂ × S)) => B p.2.2.2 (x i + p.1) := by
    have := measurable_uncurry_of_continuous_of_measurable (u := fun (δ : ℝ) (σ : S) =>
      B σ (x i + δ)) (fun σ => (hB.continuous σ).comp (by fun_prop))
      fun δ => value_measurable hB _
    exact this.comp (measurable_fst.prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  let F : (ℝ × ((Ω₁ × Ω) × (Ω₂ × S))) × ℝ → ℝ := fun p =>
    φ (fun i => p.2 + B p.1.2.2.2 (x i + p.1.1)) * ψ (p.2 + A p.1.2)
  have mF : Measurable F := (cφ.measurable.comp (measurable_pi_iff.2 fun i =>
    measurable_snd.add ((mV i).comp measurable_fst))).mul
      (cψ.measurable.comp (measurable_snd.add (mA.comp (measurable_snd.comp measurable_fst))))
  have mN : Measurable fun p : ℝ × ((Ω₁ × Ω) × (Ω₂ × S)) => ∫ ζ, ‖F (p, ζ)‖ :=
    (mF.norm.stronglyMeasurable.integral_prod_right).measurable
  have iF : Integrable F (((shiftLaw j).prod ((P₁.prod P).prod (P₂.prod Q))).prod volume) := by
    rw [integrable_prod_iff mF.aestronglyMeasurable]
    refine ⟨.of_forall fun p => I (A p.2) fun i => B p.2.2.2 (x i + p.1),
      .of_bound mN.aestronglyMeasurable C (.of_forall fun p => ?_)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ζ => norm_nonneg _)]
    exact bd (A p.2) fun i => B p.2.2.2 (x i + p.1)
  have ae : testProduct K₁ K K₂ B ψ φ x s h τ =ᵐ[testMeasure P₁ P P₂ Q j] F ∘ sort := by
    have n := nested_ae hB ev₁ ev ev₂ t0 t1 h0 h1 s0 s1
    have n' := mp.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_snd.ae n))
    filter_upwards [n'] with q hq
    have := hq q.1.1
    simp only [sort] at this
    simp only [testProduct, this, F, sort, comp_apply, A, add_comm q.1.1]
  have mP : Measurable fun p : ℝ × ((Ω₁ × Ω) × (Ω₂ × S)) =>
      pairing ψ φ (A p.2) (fun i => B p.2.2.2 (x i + p.1)) :=
    (pairing_meas cψ cφ).comp ((mA.comp measurable_snd).prodMk (measurable_pi_iff.2 mV))
  have iP : Integrable (fun p : ℝ × ((Ω₁ × Ω) × (Ω₂ × S)) =>
      pairing ψ φ (A p.2) (fun i => B p.2.2.2 (x i + p.1)))
      ((shiftLaw j).prod ((P₁.prod P).prod (P₂.prod Q))) := by
    refine .of_bound mP.aestronglyMeasurable C (.of_forall fun p => ?_)
    exact (norm_integral_le_integral_norm _).trans
      (bd (A p.2) fun i => B p.2.2.2 (x i + p.1))
  refine ⟨((mp.integrable_comp mF.aestronglyMeasurable).2 iF).congr ae.symm,
    iP.integral_prod_left, ?_⟩
  have e : ∫ q, (F ∘ sort) q ∂testMeasure P₁ P P₂ Q j =
      ∫ p, F p ∂(((shiftLaw j).prod ((P₁.prod P).prod (P₂.prod Q))).prod volume) := by
    rw [← mp.map_eq, integral_map mp.aemeasurable mF.aestronglyMeasurable]
    rfl
  rw [integral_congr_ae ae, e, integral_prod _ iF]
  exact integral_prod _ iP

end TetrominoDeposition.Goe.Jump

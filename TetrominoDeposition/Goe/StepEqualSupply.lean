/-
Le Chen. The step comparison for a second evolution known only through its single steps, first
part: the hypotheses of L:goe-step from `StepEvolution`. The proofs follow
`Supply/SiteMean.lean` and `Supply/StepSupplyClosure.lean`, for kernels in the place of
fields. Target.
-/
module

public import TetrominoDeposition.Goe.StepEvolutionTarget
public import TetrominoDeposition.Goe.StepSupplyTarget
public import TetrominoDeposition.Goe.Supply.StepSupplyClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe.StepEqual

open Supply

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {k : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ} {V : ℝ≥0}

/-- **The mean current at every site**, for one kernel. -/
theorem site_mean [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {h θ m : ℝ} (hh : 0 < h)
    (mk : Measurable (k h)) (ck : ∀ ω, Continuous (uncurry (k h ω))) (x : ℝ)
    (shift : IdentDistrib (fun ω a b => k h ω (a + x) (b + x)) (k h) P P)
    (mean : ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
      (B : S → ℝ → ℝ), LineBrownian Q V B →
      Integrable (fun q : Ω × S => forward (k h q.1) (fun x => B q.2 x + θ * x) 0) (P.prod Q) ∧
        ∫ q : Ω × S, forward (k h q.1) (fun x => B q.2 x + θ * x) 0 ∂P.prod Q = m)
    (out : OutputContinuous P k V) (hB : LineBrownian Q V B) :
    ∫ p : Ω × S, (forward (k h p.1) (fun z => B p.2 z + θ * z) x -
      (B p.2 x + θ * x)) ∂P.prod Q = m := by
  let F : S → ℝ → ℝ := fun s z => B s (z + x) - B s x + θ * z
  have hB' := line_shift hB x
  have cF (s : S) : Continuous (F s) := (hB'.continuous s).add (by fun_prop)
  have mF : Measurable F := measurable_pi_iff.2 fun z =>
    ((measurable_pi_apply z).comp hB'.measurable).add_const _
  let sh : Ω → ℝ → ℝ → ℝ := fun ω a b => k h ω (a + x) (b + x)
  have ms : Measurable sh := measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b =>
    (measurable_pi_apply (b + x)).comp ((measurable_pi_apply (a + x)).comp mk)
  have cs (ω : Ω) : Continuous (uncurry (sh ω)) :=
    (ck ω).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + x, p.2 + x))
  let G : (ℝ → ℝ → ℝ) × (ℝ → ℝ) → ℝ := fun p => ⨆ q : ℚ, p.2 q + p.1 q 0
  have mG : Measurable G := Measurable.iSup fun q =>
    ((measurable_pi_apply (q : ℝ)).comp measurable_snd).add
      ((measurable_pi_apply (0 : ℝ)).comp ((measurable_pi_apply (q : ℝ)).comp measurable_fst))
  have m1 : Measurable (Prod.map sh F) := ms.prodMap mF
  have m2 : Measurable (Prod.map (k h) F) := mk.prodMap mF
  have law : (P.prod Q).map (Prod.map sh F) = (P.prod Q).map (Prod.map (k h) F) := by
    rw [← Measure.map_prod_map P Q ms mF, ← Measure.map_prod_map P Q mk mF]
    congr 1
    exact shift.map_eq
  have ae : ∀ᵐ p : Ω × S ∂P.prod Q, forward (k h p.1) (fun z => B p.2 z + θ * z) x -
      (B p.2 x + θ * x) = G (Prod.map sh F p) := by
    filter_upwards [out S Q B hB ‖θ‖₊ (fun z => θ * z) (LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]; rfl) h hh] with p hp
    change _ = ⨆ q : ℚ, F p.2 q + sh p.1 q 0
    rw [← forward_rat (cs p.1) (cF p.2) 0]
    unfold forward
    rw [sub_eq_add_neg]
    refine ((OrderIso.addRight (-(B p.2 x + θ * x))).map_ciSup (hp.1 x)).trans ?_
    rw [← (Equiv.addRight x).iSup_comp]
    refine iSup_congr fun z => ?_
    simp only [Equiv.coe_addRight, OrderIso.addRight_apply, F, sh, zero_add]
    ring
  rw [integral_congr_ae ae, ← integral_map (φ := Prod.map sh F) m1.aemeasurable
    mG.aestronglyMeasurable, law, integral_map m2.aemeasurable mG.aestronglyMeasurable]
  rw [← (mean S Q _ hB').2]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change (⨆ q : ℚ, F p.2 q + k h p.1 q 0) = _
  rw [← forward_rat (ck p.1) (cF p.2) 0]

/-- The hypotheses of the comparison on one step evolution. -/
theorem short_evolution [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (t : StepTail P k 2) (o : OutputContinuous P k 2) (e : StepEvolution P k 2)
    (hB : TwoSidedMotion Q B) : ShortEvolution P k Q B where
  kernel :=
    { measurable h hh _ := e.measurable h hh
      continuous h hh _ ω := e.continuous h hh ω
      translation h b hh _ := e.translation h b hh }
  output h θ hh _ _ := o S Q B (twoSidedMotion_iff.1 hB) _ _ (lip_line θ) h hh
  mean h θ x hh _ _ :=
    (site_mean hh (e.measurable h hh) (e.continuous h hh) x (e.translation h x hh)
      (fun S _ Q _ B hB => e.mean h θ hh S Q B hB) o (twoSidedMotion_iff.1 hB)).trans (by ring)
  stationary h hh _ := e.zeroDrift h hh S Q B (twoSidedMotion_iff.1 hB)
  moments := current_moments e.measurable e.continuous t (twoSidedMotion_iff.1 hB)
  agreement := local_agreement t e.continuous e.agreement (twoSidedMotion_iff.1 hB) le_rfl 1

/-- **The hypotheses of L:goe-step** for a unit evolution followed by a step evolution. -/
theorem hypotheses (t : StepTailTarget) {Ω₁ : Type} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {K : Ω₁ → Field}
    (e₁ : UnitEvolution P₁ K) (e : StepEvolution P k 2) (hB : TwoSidedMotion Q B) :
    StepHypotheses P₁ (stepsOf K) P k Q B := by
  have hL := twoSidedMotion_iff.1 hB
  have t₁ := t Ω₁ P₁ _ 2 (fun h _ => steps_meas e₁.evolution h)
    (fun _ hh => steps_cont e₁.evolution hh) e₁.evolution.strip
  have t₂ := t Ω P _ 2 e.measurable e.continuous e.strip
  have cr (h : ℝ) (hh : 0 < h) (ω : Ω) : Continuous (uncurry (transposed k h ω)) :=
    (e.continuous h hh ω).comp continuous_swap
  have tr := (t Ω P (transposed k) 2 (fun h hh => measurable_pi_iff.2 fun x =>
    measurable_pi_iff.2 fun y => measurable_pi_iff.1 (measurable_pi_iff.1
      (e.measurable h hh) y) x) cr e.stripReverse).1
  exact
    { first := Supply.short_evolution t₁.1 t₁.2 e₁ hB
      second := short_evolution t₂.1 t₂.2 e hB
      confined := confined_maxima t₁.1 hL
      confinedReverse := confined_maxima tr hL
      agreementReverse := local_agreement tr cr e.agreementReverse hL (by norm_num) 0
      pair := e.pair S Q B hL }

end TetrominoDeposition.Goe.StepEqual

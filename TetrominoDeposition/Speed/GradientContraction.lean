/-
Le Chen. Clause (b1) of the StationaryGradients target: for a jointly stationary pair of
profiles evolved on the same clocks, the mean absolute difference of the gradients at a bond
is finite and non-increasing in time. Book, Chapter 14. (M4f).
-/
module

public import TetrominoDeposition.Speed.FlowContraction
public import TetrominoDeposition.Speed.StationaryGradientsTarget
public import TetrominoDeposition.Ages.StationaryEvolve

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

lemma d_pos : 0 < X.d := Real.sqrt_pos.2 X.pos

/-- Divide both profiles by d, as `Diagram.evolve` does. -/
def scale (p : Pair) : Pair := (fun j => p.1 j / X.d, fun j => p.2 j / X.d)

lemma scale_measurable : Measurable (scale X) :=
  (Measurable.of_eval fun j => (measurable_pi_apply j).div_const _).comp measurable_fst |>.prodMk
    ((Measurable.of_eval fun j => (measurable_pi_apply j).div_const _).comp measurable_snd)

/-- Divide a gradient pair field by d. -/
def fieldScale (v : ℤ → ℝ × ℝ) : ℤ → ℝ × ℝ := fun i => ((v i).1 / X.d, (v i).2 / X.d)

lemma fieldScale_measurable : Measurable (fieldScale X) :=
  Measurable.of_eval fun i =>
    ((measurable_fst.comp (measurable_pi_apply i)).div_const _).prodMk
      ((measurable_snd.comp (measurable_pi_apply i)).div_const _)

lemma gradPair_scale (p : Pair) : gradPair (scale X p) = fieldScale X (gradPair p) := by
  funext i
  simp only [gradPair, scale, fieldScale, grad]
  rw [sub_div, sub_div]

variable {X}

lemma scaled_stationary {ρ : Measure Pair} (hρ : JointlyStationary ρ) :
    JointlyStationary (ρ.map (scale X)) := by
  have hs := scale_measurable X
  refine ⟨fun d => ?_, ?_, ?_⟩
  · have hsh : Measurable (fun v : ℤ → ℝ × ℝ => shift d v) :=
      Measurable.of_eval fun x => measurable_pi_apply (x+d)
    have hg : Measurable (fun p : Pair => shift d (gradPair p)) := hsh.comp gradPair_measurable
    refine ⟨hg.aemeasurable, ?_⟩
    rw [Measure.map_map hg hs, Measure.map_map gradPair_measurable hs]
    have e1 : (fun p => shift d (gradPair p)) ∘ scale X =
        fieldScale X ∘ (fun p => shift d (gradPair p)) := by
      funext p; simp only [Function.comp_apply, gradPair_scale]; rfl
    have e2 : gradPair ∘ scale X = fieldScale X ∘ gradPair := by
      funext p; simp only [Function.comp_apply, gradPair_scale]
    rw [e1, e2, ← Measure.map_map (fieldScale_measurable X) hg,
      ← Measure.map_map (fieldScale_measurable X) gradPair_measurable, (hρ.1 d).map_eq]
  · have ha : AEStronglyMeasurable (fun p : Pair => grad p.1 0) (ρ.map (scale X)) :=
      ((grad_measurable 0).comp measurable_fst).aestronglyMeasurable
    rw [integrable_map_measure ha hs.aemeasurable]
    have e : (fun p : Pair => grad p.1 0) ∘ scale X = fun p => grad p.1 0 / X.d := by
      funext p; simp only [Function.comp_apply, scale, grad]; ring
    rw [e]
    exact hρ.2.1.div_const _
  · have ha : AEStronglyMeasurable (fun p : Pair => grad p.2 0) (ρ.map (scale X)) :=
      ((grad_measurable 0).comp measurable_snd).aestronglyMeasurable
    rw [integrable_map_measure ha hs.aemeasurable]
    have e : (fun p : Pair => grad p.2 0) ∘ scale X = fun p => grad p.2 0 / X.d := by
      funext p; simp only [Function.comp_apply, scale, grad]; ring
    rw [e]
    exact hρ.2.2.div_const _

/-- The gradient difference of `Diagram.evolve` is d times a flow bond difference. -/
lemma evolve_bond (t : ℝ) (z : Pair × Ω) :
    |grad (X.evolve t z.1.1 z.2) 0 - grad (X.evolve t z.1.2 z.2) 0| =
      X.d * evolvedBond X.N X.B (X.physical t) 0 (scale X z.1, z.2) := by
  unfold evolvedBond bondDiff grad Diagram.evolve flowOf scale
  simp only [zero_add]
  rw [← abs_of_pos (d_pos X), ← abs_mul, abs_of_pos (d_pos X)]
  congr 1
  ring

lemma physical_mono {s t : ℝ} (hst : s ≤ t) : X.physical s ≤ X.physical t :=
  Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right hst X.pos.le)

variable {ρ : Measure Pair} [IsProbabilityMeasure ρ]

/-- The mean of the gradient difference through the flow. -/
lemma lintegral_evolve (t : ℝ) :
    ∫⁻ z, ENNReal.ofReal |grad (X.evolve t z.1.1 z.2) 0 - grad (X.evolve t z.1.2 z.2) 0|
        ∂(ρ.prod X.law) =
      ENNReal.ofReal X.d * ∫⁻ z, ENNReal.ofReal (evolvedBond X.N X.B (X.physical t) 0 z)
        ∂((ρ.map (scale X)).prod X.law) := by
  simp_rw [evolve_bond, ENNReal.ofReal_mul (d_pos X).le]
  have hm : Measurable (Prod.map (scale X) (id : Ω → Ω)) := (scale_measurable X).prodMap measurable_id
  have e : (ρ.prod X.law).map (Prod.map (scale X) id) = (ρ.map (scale X)).prod X.law := by
    rw [← Measure.map_prod_map _ _ (scale_measurable X) measurable_id, Measure.map_id]
  have hg : AEMeasurable (fun z : Pair × Ω => ENNReal.ofReal (evolvedBond X.N X.B (X.physical t) 0 z))
      ((ρ.prod X.law).map (Prod.map (scale X) id)) := by
    rw [e]
    exact ENNReal.measurable_ofReal.comp_aemeasurable (evolvedBond_aemeasurable X.clocks _ _)
  have hg2 : AEMeasurable (fun z : Pair × Ω =>
      ENNReal.ofReal (evolvedBond X.N X.B (X.physical t) 0 (scale X z.1, z.2))) (ρ.prod X.law) :=
    hg.comp_measurable hm
  rw [lintegral_const_mul'' _ hg2]
  congr 1
  rw [← e, lintegral_map' hg hm.aemeasurable]
  rfl

/-- At time 0 the mean is finite. -/
lemma lintegral_zero_lt_top (hρ : JointlyStationary ρ) :
    ∫⁻ z, ENNReal.ofReal (evolvedBond X.N X.B 0 0 z) ∂(ρ.prod X.law) < ∞ := by
  have hb : ∀ᵐ z ∂(ρ.prod X.law), ENNReal.ofReal (evolvedBond X.N X.B 0 0 z) ≤
      ENNReal.ofReal |grad (side true z.1) 0| + ENNReal.ofReal |grad (side false z.1) 0| := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (search_event X.clocks.1)] with z hz
    unfold evolvedBond flowOf
    rw [flow_init reads_real hz.1.1 _ _ le_rfl, flow_init reads_real hz.1.1 _ _ le_rfl,
      ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold bondDiff side grad
    simp only [ite_true, Bool.false_eq_true, ite_false]
    calc |z.1.1 (0 + 1) - z.1.2 (0 + 1) - (z.1.1 0 - z.1.2 0)|
        = |(z.1.1 (0 + 1) - z.1.1 0) - (z.1.2 (0 + 1) - z.1.2 0)| := by ring_nf
      _ ≤ _ := abs_sub _ _
  have hf : ∀ c, AEMeasurable (fun p : Pair => ENNReal.ofReal |grad (side c p) 0|) ρ := fun c =>
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((grad_measurable 0).comp (coord_measurable c)))).aemeasurable
  have hone : ∀ c, ∫⁻ z, ENNReal.ofReal |grad (side c z.1) 0| ∂(ρ.prod X.law) = bondMean ρ c := by
    intro c
    have e := lintegral_prod_mul (μ := ρ) (ν := X.law) (g := fun _ => (1 : ℝ≥0∞)) (hf c)
      aemeasurable_const
    simp only [mul_one, lintegral_const, measure_univ] at e
    exact e
  calc _ ≤ ∫⁻ z, (ENNReal.ofReal |grad (side true z.1) 0| +
          ENNReal.ofReal |grad (side false z.1) 0|) ∂(ρ.prod X.law) := lintegral_mono_ae hb
    _ = bondMean ρ true + bondMean ρ false := by
        have ht : AEMeasurable (fun z : Pair × Ω => ENNReal.ofReal |grad (side true z.1) 0|)
            (ρ.prod X.law) :=
          (hf true).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
        rw [lintegral_add_left' ht, hone, hone]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨bondMean_lt_top hρ true, bondMean_lt_top hρ false⟩

/-- Clause (b1): `GradientContraction`. -/
theorem gradientContraction.{v} : GradientContraction.{v} := by
  intro Ω _ X ρ _ hρ
  have hρd := scaled_stationary (X := X) hρ
  haveI : IsProbabilityMeasure (ρ.map (scale X)) :=
    (Measure.isProbabilityMeasure_map_iff (scale_measurable X).aemeasurable).2 inferInstance
  set E : ℝ → ℝ≥0∞ := fun t => ∫⁻ z, ENNReal.ofReal
    |grad (X.evolve t z.1.1 z.2) 0 - grad (X.evolve t z.1.2 z.2) 0| ∂(ρ.prod X.law)
  have hmono : ∀ s t : ℝ, s ≤ t → E t ≤ E s := by
    intro s t hst
    simp only [E, lintegral_evolve]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    exact flow_contraction (ρ := ρ.map (scale X)) (P := X.law) X.clocks hρd (physical_mono (X := X) hst)
  have hfin : ∀ t : ℝ, 0 ≤ t → E t < ∞ := by
    intro t ht
    refine lt_of_le_of_lt (hmono 0 t ht) ?_
    simp only [E, lintegral_evolve]
    have h0 : X.physical 0 = 0 := by simp [Diagram.physical]
    rw [h0]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_zero_lt_top hρd)
  have hmeas : ∀ t : ℝ, Measurable fun z : Pair × Ω =>
      |grad (X.evolve t z.1.1 z.2) 0 - grad (X.evolve t z.1.2 z.2) 0| := by
    intro t
    have hE : ∀ c (y : ℤ), Measurable fun z : Pair × Ω => X.evolve t (side c z.1) z.2 y :=
      fun c y => (Diagram.evolve_joint X t y).comp
        (((coord_measurable c).comp measurable_fst).prodMk measurable_snd)
    have h1 := hE true
    have h2 := hE false
    simp only [side, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    unfold grad
    exact continuous_abs.measurable.comp (((h1 1).sub (h1 0)).sub ((h2 1).sub (h2 0)))
  have hint : ∀ t : ℝ, 0 ≤ t → Integrable (fun z : Pair × Ω =>
      |grad (X.evolve t z.1.1 z.2) 0 - grad (X.evolve t z.1.2 z.2) 0|) (ρ.prod X.law) := by
    intro t ht
    refine ⟨(hmeas t).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp only [Real.eNorm_eq_ofReal_abs, abs_abs]
    exact hfin t ht
  refine ⟨hint, fun s hs t ht hst => ?_⟩
  simp only
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (hmeas t).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (hmeas s).aestronglyMeasurable]
  exact ENNReal.toReal_mono (hfin s hs).ne (hmono s t hst)

end TetrominoDeposition.Speed

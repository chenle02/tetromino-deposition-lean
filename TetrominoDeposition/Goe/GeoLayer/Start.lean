/- Le Chen. A fair array together with a stationary row on an independent space. -/
module

public import TetrominoDeposition.Goe.GeoLayer.Laws

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Measure
open TetrominoDeposition.Goe.ExpLayer

namespace TetrominoDeposition.Goe.Geo

lemma geoLaw_half : (geometricMeasure half).map (fun j : ℕ => (j : ℝ)) = geoLaw (1/2) := by
  have h : half ≠ 0 := by
    intro he
    have := congrArg (fun p : unitInterval => (p : ℝ)) he
    norm_num [half] at this
  have m : Measurable (fun j : ℕ => (j : ℝ)) := measurable_of_countable _
  rw [geometricMeasure_eq h, map_sum m.aemeasurable]
  unfold geoLaw
  congr 1
  funext j
  rw [Measure.map_smul _ m.aemeasurable, map_dirac' m]
  norm_num [half, mul_comm]

lemma layers_law {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
    {w : T → Weights} (hw : FairWeights μ w) :
    HasLaw (fun t (p : ℕ × ℤ) => layersOf (w t) p.1 p.2)
      (infinitePi fun _ => geoLaw (1/2)) μ := by
  have := fair_prob
  let f : ℕ × ℤ → ℤ × ℤ := fun p => (-p.2, p.1 + 1)
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ e
    simp [f] at e
    exact Prod.ext e.2 e.1
  refine (joint_iff (X := fun (p : ℕ × ℤ) t => layersOf (w t) p.1 p.2)).2 ⟨?_, ?_⟩
  · intro p
    exact HasLaw.comp (Y := fun j : ℕ => (j : ℝ))
      ⟨(measurable_of_countable _).aemeasurable, geoLaw_half⟩ (hw.law (f p))
  · exact (hw.independent.precomp inj).comp (fun _ j => (j : ℝ)) (fun _ => measurable_of_countable _)

/-- Product order is array, then initial row. The row is indexed by site, the negative label. -/
lemma geoStart_of_fair {T S : Type} [MeasurableSpace T] [MeasurableSpace S]
    {μ : Measure T} {Q : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    {w : T → Weights} {W : S → ℤ → ℝ} {a b : ℝ} (h : EdgeRatios a b)
    (hw : FairWeights μ w) (pin : ∀ s, W s 0 = 0)
    (step : ∀ i, HasLaw (fun s => diff (W s) i) (geoStep a b) Q)
    (ind : iIndepFun (fun i s => diff (W s) i) Q) :
    GeoStart (μ.prod Q) a b (fun p => W p.2) (fun p => layersOf (w p.1)) := by
  have := fair_prob
  have := geoStep_prob h
  have r := (joint_iff (m := fun _ => geoStep a b) (X := fun i s => diff (W s) i)).2 ⟨step,ind⟩
  have y := layers_law hw
  have joint : HasLaw (fun p : S × T =>
      (diff (W p.1), fun z : ℕ × ℤ => layersOf (w p.2) z.1 z.2))
      ((infinitePi (fun _ : ℤ => geoStep a b)).prod
        (infinitePi fun _ : ℕ × ℤ => geoLaw (1/2))) (Q.prod μ) := by
    refine ⟨r.aemeasurable.comp_fst.prodMk y.aemeasurable.comp_snd, ?_⟩
    exact (map_prod_map_of_aemeasurable Q μ r.aemeasurable y.aemeasurable).symm.trans
      (congrArg₂ Measure.prod r.map_eq y.map_eq)
  let law : ℤ ⊕ ℕ × ℤ → Measure ℝ := Sum.elim (fun _ => geoStep a b) (fun _ => geoLaw (1/2))
  have hp : ∀ s, IsProbabilityMeasure (law s) := by
    rintro (i | z)
    exacts [geoStep_prob h, fair_prob]
  have g := (glue_preserving (fun _ : ℤ => geoStep a b)
    (fun _ : ℕ × ℤ => geoLaw (1/2))).hasLaw.comp
      (joint.comp (measurePreserving_swap (μ := μ) (ν := Q)).hasLaw)
  obtain ⟨hs, hi⟩ := (joint_iff (m := law) (P := μ.prod Q)
    (X := fun i p => Sum.elim (diff (W p.2)) (fun (z : ℕ × ℤ) => layersOf (w p.1) z.1 z.2) i)).1 g
  exact ⟨fun p => pin p.2, fun i => hs (.inl i), fun k i => hs (.inr (k,i)), hi⟩

lemma geoLaw_exp {s t : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (h : s * Real.exp t < 1) :
    Integrable (fun x : ℝ => Real.exp (t * x)) (geoLaw s) ∧
    (∫ x, Real.exp (t * x) ∂geoLaw s) = (1-s) / (1-s*Real.exp t) := by
  have e := (hasSum_geometric_of_lt_one (by positivity) h).mul_left (1-s)
  have pos (j : ℕ) : 0 ≤ (1-s)*s^j := mul_nonneg (sub_nonneg.mpr h1.le) (pow_nonneg h0 _)
  unfold geoLaw
  rw [integrable_sum_dirac_iff (by simp), integral_sum_dirac (by simp)]
  simp only [ENNReal.toReal_ofReal (pos _), Real.norm_eq_abs, abs_pow, abs_of_pos (Real.exp_pos _),
    smul_eq_mul, mul_comm t, Real.exp_natCast_mul, mul_assoc, ← mul_pow, div_eq_mul_inv]
  exact ⟨e.summable, e.tsum_eq⟩

end TetrominoDeposition.Goe.Geo

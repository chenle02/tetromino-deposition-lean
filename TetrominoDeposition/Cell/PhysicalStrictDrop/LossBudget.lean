/-
Le Chen. Addition of nonnegative integral estimates for the four classes. Book, Chapter 16
(E:tt-change-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.Interface

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell.PhysicalStrictDrop

/-- An upper bound on the integral of the positive part. -/
structure Budget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) (C : ℝ) :
    Prop where
  meas : Measurable f
  nonneg : 0 ≤ C
  bound : (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) ≤ ENNReal.ofReal C

namespace Budget

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
  {c d k t : ℝ}

lemma add (hf : Budget P f c) (hg : Budget P g d) :
    Budget P (fun ω => f ω + g ω) (c + d) := by
  refine ⟨hf.meas.add hg.meas,add_nonneg hf.nonneg hg.nonneg,?_⟩
  refine le_trans (lintegral_mono fun _ => ENNReal.ofReal_add_le) ?_
  rw [lintegral_add_left hf.meas.ennreal_ofReal,ENNReal.ofReal_add hf.nonneg hg.nonneg]
  exact add_le_add hf.bound hg.bound

lemma scale (hf : Budget P f c) (hk : 0 ≤ k) :
    Budget P (fun ω => k * f ω) (k*c) := by
  refine ⟨measurable_const.mul hf.meas,mul_nonneg hk hf.nonneg,?_⟩
  simp_rw [ENNReal.ofReal_mul hk]
  rw [lintegral_const_mul _ hf.meas.ennreal_ofReal]
  exact mul_le_mul_right hf.bound _

lemma exp (hm : Measurable f) (hc : 0 ≤ c)
    (h : (∫⁻ ω, ENNReal.ofReal (Real.exp (t * f ω)) ∂P) ≤ ENNReal.ofReal c) :
    Budget P (fun ω => Real.exp (t * f ω)) c :=
  ⟨Real.measurable_exp.comp (measurable_const.mul hm),hc,h⟩

lemma event [IsProbabilityMeasure P] {E : Set Ω} (he : MeasurableSet E) (hp : P.real E ≤ c) :
    Budget P (E.indicator (fun _ => (1 : ℝ))) c := by
  refine ⟨measurable_const.indicator he,measureReal_nonneg.trans hp,?_⟩
  have hid (ω : Ω) : ENNReal.ofReal (E.indicator (fun _ => (1 : ℝ)) ω) =
      E.indicator (fun _ => (1 : ENNReal)) ω := by
    by_cases h : ω ∈ E <;> simp [h]
  simp_rw [hid]
  refine (lintegral_indicator_one he).trans_le ?_
  exact (ofReal_measureReal (μ := P) (s := E)).symm.trans_le (ENNReal.ofReal_le_ofReal hp)

lemma finish (hf : Budget P f c) (h : ∀ᵐ ω ∂P, g ω ≤ f ω) (hb : c ≤ d) :
    (∫⁻ ω, ENNReal.ofReal (g ω) ∂P) ≤ ENNReal.ofReal d := by
  refine le_trans (lintegral_mono_ae ?_) (hf.bound.trans (ENNReal.ofReal_le_ofReal hb))
  filter_upwards [h] with ω hw
  exact ENNReal.ofReal_le_ofReal hw

end Budget
end TetrominoDeposition.Cell.PhysicalStrictDrop

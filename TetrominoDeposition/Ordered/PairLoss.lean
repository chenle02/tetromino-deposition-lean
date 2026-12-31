module

public import TetrominoDeposition.Ordered.PairWeights
public import TetrominoDeposition.Ordered.Remainder

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {O X F A : Type*} [MeasurableSpace O] [MeasurableSpace X]
  [MeasurableSpace F] [MeasurableSpace A] {τ : Measure O} {Q : Measure X}
  {ν : Measure F} {ρ : Measure A} {m b : ℕ} {ε η M q C θ c S D R : ℝ}

variable {l r : Experiment (O × X)} [IsProbabilityMeasure τ] [IsProbabilityMeasure Q]
  {T : Tests (Joint O X) m}

lemma discarded_pair (hl : l.Bounds (τ.prod Q) c M S D R)
    (hr : r.Bounds (τ.prod Q) c M S D R) (hc : 0 ≤ c) (hD : 0 ≤ D)
    {V : Set (Joint O X)} (hv : MeasurableSet V)
    (hgood : ∀ z, (rearrange z).1 ∉ l.bad → (rearrange z).2 ∉ r.bad →
      0 < mass (paired l r) z → z ∈ V) :
    c^2 * (weighted (jointLaw τ Q) (paired l r)).real Vᶜ ≤ 2*D*S := by
  obtain ⟨hn, _, _, hi, _⟩ := paired_bounds hl hr hc
  have ha := separate (hl.sum_int.indicator hl.bad_meas) hr.sum_int
  have hb := separate hl.sum_int (hr.sum_int.indicator hr.bad_meas)
  rw [weighted_real hv.compl hn hi, ← integral_indicator hv.compl]
  have hp := separate_ae hl.range hr.range
  have hh := integral_mono_ae (hi.indicator hv.compl) (ha.1.add hb.1)
  apply le_trans (b := c^2 * ∫ z, (l.bad.indicator l.sum (rearrange z).1 * r.sum (rearrange z).2 +
      l.sum (rearrange z).1 * r.bad.indicator r.sum (rearrange z).2) ∂jointLaw τ Q)
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
    apply hh
    filter_upwards [hp] with z hz
    have h1 : 0 ≤ l.sum (rearrange z).1 := add_nonneg hz.1.1 hz.1.2.1
    have h2 : 0 ≤ r.sum (rearrange z).2 := add_nonneg hz.2.1 hz.2.2.1
    have h0 := mul_nonneg h1 h2
    have hno := hgood z
    rw [mass_paired] at hno
    have hzero (hnv : z ∉ V) (ha : (rearrange z).1 ∉ l.bad) (hb : (rearrange z).2 ∉ r.bad) :
        l.sum (rearrange z).1 * r.sum (rearrange z).2 ≤ 0 := le_of_not_gt (mt (hno ha hb) hnv)
    simp only [Pi.add_apply, indicator, mass_paired, mem_compl_iff]
    split_ifs <;> first | linarith | simpa only [zero_mul, mul_zero, add_zero] using hzero (by assumption) (by assumption) (by assumption)
  · rw [integral_add ha.1 hb.1, ha.2, hb.2, integral_indicator hl.bad_meas,
      integral_indicator hr.bad_meas]
    have h1 := (hl.sum_bounds hc).2.2.2.2
    have h2 := (hr.sum_bounds hc).2.2.2.2
    have h3 := mul_le_mul hl.exception h2.2 h2.1 hD
    have h4 := mul_le_mul hr.exception h1.2 h1.1 hD
    linarith

end TetrominoDeposition.Ordered

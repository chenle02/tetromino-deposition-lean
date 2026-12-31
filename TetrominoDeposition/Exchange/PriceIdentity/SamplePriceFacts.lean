/-
Le Chen. Pointwise nonnegativity and lintegral forms of the physical sample price
field on good clocks.
-/
module

public import TetrominoDeposition.Exchange.PriceIdentity.PriceLintegral

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

section Facts

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Counts} {B : Ω → Bits} {α W ζ g : ℝ} {W' : ℕ → ℝ} {good : Set Ω}

lemma sample_price_nonneg (_hGood : GoodSet P N B ζ good) (n : ℕ) (l : Ordered.Offers)
    (o : Cut) (ω : Ω) : 0 ≤ ((priceFamily N B α W' ζ g good).sample n l).price o ω := by
  have hhr0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 + ζ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hhor : (((n : ℝ) ^ (1 + ζ)).toNNReal : ℝ) = (n : ℝ) ^ (1 + ζ) := Real.coe_toNNReal _ hhr0
  have hval : ((priceFamily N B α W' ζ g good).sample n l).price o ω =
      if ω ∈ good then
        ∫ bp in PriceSample.priceSet (N ω) (B ω) ((n : ℝ) ^ (1 + ζ) - o.1).toNNReal
            (((n : ℝ) ^ (1 + ζ)).toNNReal) l o,
          PriceSample.priceInt (N ω) (B ω) ((n : ℝ) ^ (1 + ζ) - o.1).toNNReal
            (((n : ℝ) ^ (1 + ζ)).toNNReal) l o bp
      else 0 := by
    rfl
  rw [hval]
  by_cases hw : ω ∈ good
  · rw [ite_eq_left hw]
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall fun bp => PriceTable.priceInt_nonneg
  · rw [ite_eq_right hw]

lemma ofReal_sample_price (hGood : GoodSet P N B ζ good) (n : ℕ) (l : Ordered.Offers)
    (o : Cut) (ω : Ω) (hw : ω ∈ good) :
    ENNReal.ofReal (((priceFamily N B α W' ζ g good).sample n l).price o ω) =
      ∫⁻ bp in PriceSample.priceSet (N ω) (B ω) ((n : ℝ) ^ (1 + ζ) - o.1).toNNReal
          (((n : ℝ) ^ (1 + ζ)).toNNReal) l o,
        ENNReal.ofReal (PriceSample.priceInt (N ω) (B ω) ((n : ℝ) ^ (1 + ζ) - o.1).toNNReal
          (((n : ℝ) ^ (1 + ζ)).toNNReal) l o bp) ∂volume := by
  have hhr0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 + ζ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hhor : (((n : ℝ) ^ (1 + ζ)).toNNReal : ℝ) = (n : ℝ) ^ (1 + ζ) := Real.coe_toNNReal _ hhr0
  have hval : ((priceFamily N B α W' ζ g good).sample n l).price o ω =
      if ω ∈ good then
        ∫ bp in PriceSample.priceSet (N ω) (B ω) ((n : ℝ) ^ (1 + ζ) - o.1).toNNReal
            (((n : ℝ) ^ (1 + ζ)).toNNReal) l o,
          PriceSample.priceInt (N ω) (B ω) ((n : ℝ) ^ (1 + ζ) - o.1).toNNReal
            (((n : ℝ) ^ (1 + ζ)).toNNReal) l o bp
      else 0 := by
    rfl
  rw [hval, ite_eq_left hw]
  exact ofReal_priceInt_setInt (l := l) (o := o) (hGood.2.2.1 ω hw) hhor hhr0

lemma sample_price_eq_toReal (hGood : GoodSet P N B ζ good) (n : ℕ) (l : Ordered.Offers)
    (o : Cut) (ω : Ω) (hw : ω ∈ good) :
    ((priceFamily N B α W' ζ g good).sample n l).price o ω =
      (∫⁻ bp in PriceSample.priceSet (N ω) (B ω) ((n : ℝ) ^ (1 + ζ) - o.1).toNNReal
          (((n : ℝ) ^ (1 + ζ)).toNNReal) l o,
        ENNReal.ofReal (PriceSample.priceInt (N ω) (B ω) ((n : ℝ) ^ (1 + ζ) - o.1).toNNReal
          (((n : ℝ) ^ (1 + ζ)).toNNReal) l o bp) ∂volume).toReal := by
  have hL := ofReal_sample_price (α := α) (W' := W') (ζ := ζ) (g := g) hGood n l o ω hw
  have hnn := sample_price_nonneg (α := α) (W' := W') (ζ := ζ) (g := g) hGood n l o ω
  rw [← hL]
  exact (ENNReal.toReal_ofReal hnn).symm

end Facts

end TetrominoDeposition.Exchange.PriceIdentity

/-
Le Chen. Lintegral forms of the cut measure cuts and of the untruncated price on
good clocks (conversions for Tonelli without integrability barriers).
-/
module

public import TetrominoDeposition.Exchange.PriceTable.CappedLe
public import TetrominoDeposition.Exchange.PriceTable.PriceField

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

lemma cuts_lintegral {α : unitInterval} {N : ℝ} {F : Cut → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ o, F o ∂Exchange.cuts (α : ℝ) N) =
      ENNReal.ofReal (α : ℝ) * ∫⁻ t in Set.Ioo (0:ℝ) N, (∑' z : ℤ, F (t, z)) ∂volume := by
  have hNν : SFinite (Measure.count : Measure ℤ) := inferInstance
  have hprod := lintegral_prod F (μ := ENNReal.ofReal (α : ℝ) • volume.restrict (Set.Ioo (0:ℝ) N))
    (ν := Measure.count) hF.aemeasurable
  unfold Exchange.cuts
  rw [hprod]
  have hinner : ∀ t : ℝ, (∫⁻ z : ℤ, F (t, z) ∂Measure.count) = ∑' z : ℤ, F (t, z) :=
    fun t => lintegral_count _
  simp_rw [hinner]
  rw [lintegral_smul_measure]
  simp only [smul_eq_mul]

lemma ofReal_priceInt_setInt {n : Counts} {b : Bits} {t horReal : ℝ} {hor : Time}
    {l : Ordered.Offers} {o : Cut} (hn : good n) (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) :
    ENNReal.ofReal (∫ bp in PriceSample.priceSet n b t.toNNReal hor l o,
        PriceSample.priceInt n b t.toNNReal hor l o bp) =
      ∫⁻ bp in PriceSample.priceSet n b t.toNNReal hor l o,
        ENNReal.ofReal (PriceSample.priceInt n b t.toNNReal hor l o bp) ∂volume := by
  have hint : IntegrableOn (PriceSample.priceInt n b t.toNNReal hor l o)
      (PriceSample.priceSet n b t.toNNReal hor l o) :=
    PriceTable.priceInt_integrable (l := l) (o := o) hn t horReal hhor hhr0
  have hnn : 0 ≤ᵐ[volume.restrict (PriceSample.priceSet n b t.toNNReal hor l o)]
      PriceSample.priceInt n b t.toNNReal hor l o :=
    Filter.Eventually.of_forall fun bp => PriceTable.priceInt_nonneg (n := n) (b := b) (r := t.toNNReal)
      (hor := hor) (l := l) (o := o) (bp := bp)
  exact ofReal_integral_eq_lintegral_ofReal hint hnn

lemma priceInt_lintegral_ne_top {n : Counts} {b : Bits} {t horReal : ℝ} {hor : Time}
    {l : Ordered.Offers} {o : Cut} (hn : good n) (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) :
    (∫⁻ bp in PriceSample.priceSet n b t.toNNReal hor l o,
      ENNReal.ofReal (PriceSample.priceInt n b t.toNNReal hor l o bp) ∂volume) ≠ ⊤ := by
  rw [← ofReal_priceInt_setInt hn hhor hhr0]
  exact ENNReal.ofReal_ne_top

end TetrominoDeposition.Exchange.PriceIdentity

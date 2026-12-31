/-
Le Chen. The identity at one fixed price, written over the length r = H - t of the
continuation: this form gives `PriceCutIdentity`.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.CoreFromCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits} {good : Set Ω} {ζ : ℝ}

/-- The price density of the cut at (H - r, z), whose continuation has length r. -/
def lengthDens (N : Ω → Counts) (B : Ω → Bits) (H : ℝ) (l : Ordered.Offers) (bp r : ℝ) (z : ℤ)
    (ω : Ω) : ℝ≥0∞ :=
  if bp ∈ PriceSample.priceSet (N ω) (B ω) r.toNNReal H.toNNReal l (H - r, z) then
    ENNReal.ofReal (PriceSample.priceInt (N ω) (B ω) r.toNNReal H.toNNReal l (H - r, z) bp) else 0

lemma lintegral_reflect (H : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioo (0 : ℝ) H, f t) = ∫⁻ r in Ioo (0 : ℝ) H, f (H - r) := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_sub_left_eq_self _ H]
  refine lintegral_congr fun r => ?_
  have h : H - r ∈ Ioo (0 : ℝ) H ↔ r ∈ Ioo (0 : ℝ) H := by
    simp only [mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hr : r ∈ Ioo (0 : ℝ) H
  · rw [indicator_of_mem (h.2 hr), indicator_of_mem hr]
  · rw [indicator_of_notMem (fun h' => hr (h.1 h')), indicator_of_notMem hr]

/-- The total over the cuts is the total over the lengths and the columns. -/
lemma total_by_length (hMC : MarkedClocks α P N B) (hG : GoodSet P N B ζ good) {H : ℝ}
    (hH : 0 ≤ H) (l : Ordered.Offers) (bp : ℝ) :
    ∫⁻ o, ∫⁻ ω, priceDens N B good H l ((o, ω), bp) ∂P ∂cuts (α : ℝ) H =
      ENNReal.ofReal (α : ℝ) *
        ∫⁻ r in Ioo (0 : ℝ) H, ∫⁻ ω, (∑' z : ℤ, lengthDens N B H l bp r z ω) ∂P := by
  have hD : Measurable (fun q : Cut × Ω => priceDens N B good H l (q, bp)) :=
    Measurable.comp (g := priceDens N B good H l) (f := fun q : Cut × Ω => (q, bp))
      (priceDens_meas hMC hG hH l) (by fun_prop)
  rw [cuts_lintegral (F := fun o => ∫⁻ ω, priceDens N B good H l ((o, ω), bp) ∂P)
    hD.lintegral_prod_right', lintegral_reflect]
  congr 1
  refine lintegral_congr fun r => ?_
  have hs : ∀ z : ℤ, AEMeasurable (fun ω => priceDens N B good H l (((H - r, z), ω), bp)) P :=
    fun z => (Measurable.comp (g := fun q : Cut × Ω => priceDens N B good H l (q, bp))
      (f := fun ω : Ω => (((H - r, z) : Cut), ω)) hD (by fun_prop)).aemeasurable
  rw [← lintegral_tsum hs]
  refine lintegral_congr_ae ?_
  filter_upwards [hG.2.1] with ω hω
  refine tsum_congr fun z => ?_
  simp only [priceDens, lengthDens, sub_sub_cancel, hω, true_and]

end TetrominoDeposition.Exchange.PriceIdentity

namespace TetrominoDeposition.Exchange

open Graphical Cell

/-- `PriceCutIdentity` over the lengths of the continuation. -/
def PriceLengthIdentity.{u} : Prop :=
  ∀ (α : unitInterval), 0 < (α : ℝ) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Graphical.Counts) (B : Ω → Bits) (ζ : ℝ) (good : Set Ω),
      MarkedClocks α P N B → GoodSet P N B ζ good →
      ∀ n : ℕ, 0 < n → ∀ l : Ordered.Offers, (∀ k : Fin l.size, l.site k < l.j) →
        ∀ᵐ bp : ℝ, 0 ≤ PriceIdentity.meanChange P N B ((n : ℝ) ^ (1 + ζ)) l bp ∧
          ENNReal.ofReal (α : ℝ) * ∫⁻ r in Ioo (0 : ℝ) ((n : ℝ) ^ (1 + ζ)),
              ∫⁻ ω, (∑' z : ℤ, PriceIdentity.lengthDens N B ((n : ℝ) ^ (1 + ζ)) l bp r z ω) ∂P =
            ENNReal.ofReal (PriceIdentity.meanChange P N B ((n : ℝ) ^ (1 + ζ)) l bp)

theorem priceCutIdentity_of_length.{u} (h : PriceLengthIdentity.{u}) : PriceCutIdentity.{u} := by
  intro α hα Ω _ P _ N B ζ good hMC hG n hn l hl
  filter_upwards [h α hα Ω P N B ζ good hMC hG n hn l hl] with bp hbp
  exact ⟨hbp.1, (PriceIdentity.total_by_length hMC hG (by positivity) l bp).trans hbp.2⟩

end TetrominoDeposition.Exchange

/-
Le Chen. T:sh-order, I12a. The physical cut price has finite mass. Tonelli step adapted
from Bar.IdentityFromParts. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightIntegralsProofDensity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Integrals

open Graphical (Time Counts Clocks)
open Bar

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {H : Time} {G : Set Ω} {ζ : ℝ}

def reader (N : Ω → Counts) (ζ : ℝ) (G : Set Ω) (l : Ordered.Offers) :=
  (barFamily N (fun _ => 0) ζ 0 G).sample 2 l

lemma reader_total (hn : Clocks P N) (hG : Exchange.GoodSet P N (fun _ _ => true) ζ G)
    (hH : ((2 : ℕ) : ℝ) ^ (1+ζ) = H) (l : Ordered.Offers) :
    (∫⁻ o, ∫⁻ ω, ENNReal.ofReal ((reader N ζ G l).price o ω) ∂P ∂Exchange.cuts 1 H) =
       ∫⁻ b, ∫⁻ o, ∫⁻ ω, barDens N G H l ((o,ω),b) ∂P ∂Exchange.cuts 1 H := by
  have hd := barDensMeas scoresMeas Ω N G hn.1 hG.1 hG.2.2.1 H l
  have he := priceIsDens Ω P N (fun _ => 0) ζ 0 G hn hG 2 l
  rw [hH] at he
  have h₁ : (∫⁻ o, ∫⁻ ω, ENNReal.ofReal ((reader N ζ G l).price o ω) ∂P
      ∂Exchange.cuts 1 H) =
      ∫⁻ x, (∫⁻ b, barDens N G H l (x,b)) ∂((Exchange.cuts 1 H).prod P) := by
    rw [lintegral_prod _ hd.lintegral_prod_right'.aemeasurable]
    exact lintegral_congr fun o => lintegral_congr (he o)
  rw [h₁,lintegral_lintegral_swap (f := fun x b => barDens N G H l (x,b)) hd.aemeasurable]
  exact lintegral_congr fun _ => lintegral_prod _ (hd.comp measurable_prodMk_right).aemeasurable

omit [IsProbabilityMeasure P] in
lemma price_agrees (units : PriceUnits) (hG : Exchange.GoodSet P N (fun _ _ => true) ζ G)
    (hH : ((2 : ℕ) : ℝ) ^ (1+ζ) = H) (l : Ordered.Offers) :
    Function.uncurry (reader N ζ G (uprightOffers l)).price =ᵐ[(Exchange.cuts 1 H).prod P]
      Function.uncurry (fun o ω => 16 * priceCut N H l o ω) := by
  have ho : ∀ᵐ o ∂Exchange.cuts 1 H, o.1 ∈ Ioo (0:ℝ) (H:ℝ) := by
    unfold Exchange.cuts
    rw [ENNReal.ofReal_one,one_smul]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ho,
    Measure.quasiMeasurePreserving_snd.ae hG.2.1] with x hx hω
  have ht : ((H:ℝ)-x.1.1).toNNReal ≤ H := by
    rw [Real.toNNReal_le_iff_le_coe]
    exact sub_le_self _ hx.1.le
  have he := (units _ (hG.2.2.1 x.2 hω) _ _ ht l x.1).2.2.1
  simp only [Function.uncurry,reader,barFamily,hH,Real.toNNReal_coe,
    hω,ite_true,priceCut]
  exact (div_eq_iff (by norm_num : (16:ℝ) ≠ 0)).mp he |>.trans (mul_comm _ _)

theorem price_physical (atPrice : BarPriceAt.{u}) (units : PriceUnits)
    (hn : Clocks P N) (hH : 0 < H) (A : Finset ℤ) (hA : A.Nonempty)
    (f : ℤ → ℝ) (j : ℤ) (hj : ∀ i ∈ A, i < j) :
    let l := Gaussian.FlatSide.experiment A hA f j
    let T := fun i => ∫ ω, barSquare A hA (fun a => 4*f a) H i (N ω) ∂P
    let ν := Exchange.cuts 1 H
    Integrable (Function.uncurry (priceCut N H l)) (ν.prod P) ∧
      0 ≤ T (j+1) - T j ∧
      16 * (∫ o, ∫ ω, priceCut N H l o ω ∂P ∂ν) = 1/2 * (T (j+1) - T j) := by
  intro l T ν
  obtain ⟨ζ,hζ⟩ := horizon hH
  obtain ⟨G,hG⟩ := exists_goodSet hn ζ
  have h := density_total atPrice hn hG H A hA (fun a => 4*f a) j hj
  have ht := (reader_total hn hG hζ (uprightOffers l)).trans h.2
  have hs := familyPrice scoresMeas Ω P N (fun _ => 0) ζ 0 G hn hG 2 (uprightOffers l)
  obtain ⟨hi,he⟩ := real_mass hs.1 hs.2.2.1 (price_agrees units hG hζ l) ht
    ENNReal.ofReal_ne_top
  refine ⟨?_,?_,?_⟩
  · refine (hi.div_const 16).congr (.of_forall fun p => ?_)
    change 16 * priceCut N H l p.1 p.2 / 16 = priceCut N H l p.1 p.2
    ring
  · have h0 : 0 ≤ (1/2:ℝ) * (T (j+1)-T j) := h.1
    linarith
  · simp_rw [integral_const_mul] at he
    exact he.trans (ENNReal.toReal_ofReal h.1)

end TetrominoDeposition.Sh.Upright.Integrals

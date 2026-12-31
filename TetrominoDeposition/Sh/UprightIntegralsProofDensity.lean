/-
Le Chen. T:sh-order, I12a. The fixed-price law integrated in the price. Uses Bar.PriceAt.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightIntegralsProofMass

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Integrals

open Graphical (Time Counts Clocks)
open Bar

open Exchange.PriceIdentity (tiePrices tiePrices_ae)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {H : Time} {G : Set Ω} {l : Ordered.Offers}

omit [MeasurableSpace Ω] in
/-- Off the exceptional prices the boundary reader at a clock time is
the integrand of the fixed-price law at the reflected age. -/
lemma reflected {b : ℝ} (hb : b ∉ tiePrices l) (r : ℝ) {ω : Ω} (hω : ω ∈ G) (z : ℤ) :
    barDens N G (H:ℝ) l ((((H:ℝ)-r,z),ω),b) =
      ENNReal.ofReal (tieGain (N ω) r.toNNReal H l b z) := by
  rw [tieGain_eq hb ((H:ℝ)-r) z]
  unfold barDens
  dsimp only
  rw [sub_sub_cancel,Real.toNNReal_coe]
  by_cases h : b ∈ priceSet move (N ω) edgeMarks r.toNNReal H l ((H:ℝ)-r,z)
  · rw [ite_eq_left ⟨hω,h⟩,ite_eq_left h]
  · rw [ite_eq_right fun h' => h h'.2,ite_eq_right h,ENNReal.ofReal_zero]

/-- The total physical mass before division by sixteen. The finite tie
set can be discarded only here, when integrating over prices. -/
theorem density_total (atPrice : BarPriceAt.{u}) (hn : Clocks P N)
    {ζ : ℝ} (hG : Exchange.GoodSet P N (fun _ _ => true) ζ G)
    (H : Time) (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ)
    (hj : ∀ i ∈ A, i < j) :
    let l := Gaussian.FlatSide.experiment A hA f j
    let D := (1/2 : ℝ) * ((∫ ω, barSquare A hA f H (j+1) (N ω) ∂P) -
      ∫ ω, barSquare A hA f H j (N ω) ∂P)
    0 ≤ D ∧ (∫⁻ b, ∫⁻ o, ∫⁻ ω, barDens N G H l ((o,ω),b) ∂P ∂Exchange.cuts 1 H) =
      ENNReal.ofReal D := by
  intro l D
  have hd := barDensMeas scoresMeas Ω N G hn.1 hG.1 hG.2.2.1 H l
  have hm := (change_mean baseChangeValue barScoreRead barScoreShift barClockLaw
    barSquareInt hn H A hA f j hj).2
  refine baseMass Ω P N hn H A hA f j hj
    (fun b => ∫⁻ o, ∫⁻ ω, barDens N G H l ((o,ω),b) ∂P ∂Exchange.cuts 1 H) ?_
  filter_upwards [tiePrices_ae l] with b hb
  have h := atPrice Ω P N hn H A hA f j hj b
  rw [hm b]
  refine ⟨sub_nonneg.mpr h.1,Eq.trans ?_ h.2⟩
  rw [density_sites hd b,← restrict_Ioo_eq_restrict_Ioc]
  exact lintegral_congr fun r => lintegral_congr_ae
    (hG.2.1.mono fun ω hω => tsum_congr (reflected hb r hω))

end TetrominoDeposition.Sh.Upright.Integrals

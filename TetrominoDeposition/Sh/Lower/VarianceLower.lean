/-
Le Chen. C2 of P:sh-contacts. Positive increments up to the cutoff, and the lower
variance bounds for anchors and columns. Book, Chapter 20 (E:sh-contacts-4, E:sh-contacts-5).
-/
module

public import TetrominoDeposition.Sh.Lower.VarianceSum
public import TetrominoDeposition.Sh.Lower.VarianceColumn
public import TetrominoDeposition.Sh.Lower.VarianceScale

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Lower

open Graphical Cell.Competition

universe u

lemma variance_lower (hid : AnchorPriceIdentity.{u}) (hprice : AnchorPriceLower.{u})
    {a K : ℝ} {T : Time} (ha : 0 < a) (hT : 2 ≤ T)
    (hdata : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, T ≤ t →
      MemLp (anchorScore N t 0 0) 2 P ∧
      MemLp (fun ω => anchorScore N t 0 (-1) ω - anchorScore N t 0 0 ω) 2 P ∧
      (∫ ω, (anchorScore N t 0 (-1) ω - anchorScore N t 0 0 ω)^2 ∂P) ≤ K ∧
      ∀ n : ℕ, 1 ≤ n → (∫ ω, |anchorDiff N t n ω| ∂P) ≤ 2 * anchorMad P N t 0 ∧
        ((n:ℝ) ≤ a * (t:ℝ) / (1+anchorMad P N t 0)^2 →
          P.real {ω | ¬ anchorMeet N t n ω} ≤ 1/4)) :
    AnchorVarianceLower.{u} := by
  obtain ⟨e,he,hp⟩ := hprice (1/8) (by norm_num)
  obtain ⟨b,U,hb,hUT,hscale⟩ := quarter_threshold ha (half_pos he) K T
  let c := min (min a (e/2)) (min b (b^2))
  have hca : c ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hce : c ≤ e/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hcb : c ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hcb₂ : c ≤ b^2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c,U,by unfold c; positivity,hT.trans hUT,?_⟩
  intro Ω _ P _ N hN t ht
  obtain ⟨hF,hd,hK,hx⟩ := hdata Ω P N hN t (hUT.trans ht)
  have ht₂ := hT.trans (hUT.trans ht)
  let L := anchorMad P N t 0
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  let R := a * (t:ℝ) / (1+L)^2
  have hstep (n : ℕ) (hn : 1 ≤ n) (hr : (n:ℝ) ≤ R) :
      e/2 ≤ ∑ i ∈ priceMesh L, anchorPriceGain P N t n i ∧
      (∑ i ∈ priceMesh L, anchorPriceGain P N t n i) ≤
        anchorHalfMoment P N t (n+1) - anchorHalfMoment P N t n := by
    obtain ⟨hi,_,hz,hpos,hs⟩ := hid Ω P N hN t ht₂ n hn
    obtain ⟨hu,hm⟩ := hx n hn
    have hw := window_mass (E := anchorMeet N t n) hL (hi.integrable one_le_two) hz hu (hm hr)
    exact window_bounds he hw (hp Ω P N hN t ht₂ n hn (priceMesh L : Set ℤ)).2.2 hpos hs
  have hcut : (e/2) * (⌊R⌋₊ : ℝ) ≤ 70*(1+L)*L := by
    refine window_budget (N := N) (P := P) (t := t) hL ?_ _ ?_
    · intro j hj
      obtain ⟨hi,hj₀,_⟩ := hid Ω P N hN t ht₂ j hj
      exact ⟨hi.integrable one_le_two,hj₀,(hx j hj).1⟩
    · intro j hj hnr
      exact (hstep j hj ((show (j:ℝ) ≤ (⌊R⌋₊ : ℝ) by exact_mod_cast hnr).trans
        (Nat.floor_le (by unfold R; positivity)))).1
  obtain ⟨hl,herr⟩ := hscale t ht L hL hcut
  obtain ⟨hv,hH,hw⟩ := both_variances hF hd hK hb hl herr
  have hs := mul_le_mul_of_nonneg_right hcb₂ (Real.sqrt_nonneg (t:ℝ))
  refine ⟨?_, (mul_le_mul_of_nonneg_right hcb (by positivity)).trans hl, hF,
    hs.trans hv, hH, hs.trans hw⟩
  intro n hn hr
  have hnr : (n:ℝ) ≤ R := hr.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hca t.coe_nonneg) (sq_nonneg _))
  exact hce.trans ((hstep n hn hnr).1.trans (hstep n hn hnr).2)

end TetrominoDeposition.Sh.Lower

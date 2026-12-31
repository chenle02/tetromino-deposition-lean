/-
Le Chen. T:sh-order, I12d. P:sh-bar-exchange, B4. The full Lᵖ bound by separating the
gradient event from its complement. Adapted from Sh.CutMass.Mass. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMassProofPolynomial
public import TetrominoDeposition.Sh.UprightMassProofCells

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

namespace Mass

open Graphical (Counts Time Clocks good)
open Shells.Variables (Scales)
open Exchange (Cut cuts)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {d : Data} {m : Counts} {o : Cut}
  {C₀ c₀ C₅ P₅ D₀ p ε J ζ : ℝ}

lemma restricted_mass (U : PriceUnits) (cap : Witness.PriceCap)
    (hN : Clocks P N) (hd : d.Allowed S C₀ c₀)
    {K : ℝ} {V : Set Cut} {E : Set Ω}
    (h : NormBound P (Eᶜ.indicator (fun ω => d.mass (N ω) univ)) p K)
    (hz : ∀ ω ∈ E, good (N ω) → d.mass (N ω) V = 0) :
    NormBound P (fun ω => d.mass (N ω) V) p K := by
  refine dominated h (mass_meas U hN hd V) ?_
  filter_upwards [sections U cap hN hd, Cell.search_event hN] with ω hi hm
  rw [Real.norm_eq_abs, abs_of_nonneg (mass_nonneg d _ _)]
  by_cases he : ω ∈ E
  · rw [indicator_of_notMem (notMem_compl_iff.mpr he),hz ω he hm.1]
  · rw [indicator_of_mem (mem_compl he)]
    exact mass_mono hi.1 V

lemma total (U : PriceUnits) (cap : Witness.PriceCap) (rd : Readers)
    (tails : SizeTails.{u} S) (sharp : Sharp.{u} S)
    (hC : 2 ≤ C₀) (hc : 0 < c₀) (hP : 0 < P₅)
    (grad : GradientBound.{u} S C₀ c₀ C₅ P₅) :
    ∀ p ε : ℝ, 1 ≤ p → 0 < ε → OnRange.{u} S C₀ c₀ fun C _ _ P N d =>
      (∀ᵐ ω ∂P, Integrable (d.weight (N ω)) (cuts 1 d.H)) ∧
      NormBound P (fun ω => d.mass (N ω) univ) p (C * d.n ^ ε) := by
  intro p ε hp hε
  let J := (4*C₀)*(2*p)
  have hJ : 0 < J := by unfold J; positivity
  obtain ⟨D,G,hD,hG,hg⟩ := grad
  obtain ⟨A,r,hA,hr,h₁⟩ := poly U cap tails hC hc (show 1 ≤ 2*p by linarith)
  obtain ⟨B,s,hB,_,h₂⟩ := hg J hJ
  obtain ⟨M,t,hM,_,h₃⟩ := sharp C₀ c₀ D p (ε/2) hC hc hD hp (by positivity)
  obtain ⟨v,h₄⟩ := growth hP (by positivity : 0 < ε/2)
  refine ⟨M+A*B^(2*p)⁻¹,max r (max s (max t v)),by positivity,hr.trans (le_max_left _ _),?_⟩
  intro d hn hd Ω _ P _ N hN
  simp only [max_le_iff] at hn
  obtain ⟨nr,ns,nt,nv⟩ := hn
  have hI := (sections U cap hN hd).mono fun _ hw => hw.1
  refine ⟨hI,?_⟩
  have hu := h₁ d nr hd Ω P N hN
  let E := N ⁻¹' G d
  have hE : MeasurableSet E := hN.1 (hG d).1
  have he : P.real Eᶜ ≤ B*d.n^(-J) := h₂ d ns hd Ω P N hN
  have hv := h₃ d nt hd Ω P N hN
  have hK := (h₄ d.n nv).2.2
  have hn' := zero_lt_one.trans_le hd.1
  have low := scale_bound hv (by positivity : 0 ≤ d.n^(ε/2))
    (show d.n^(ε/2) * (M*d.n^(ε/2)) ≤ M*d.n^ε by
      rw [mul_left_comm, ← Real.rpow_add hn', add_halves])
  have high := rare hp hd.1 hA.le hB.le hu hE.compl he
    (show 4*C₀ - J / (2*p) ≤ ε by
      unfold J
      rw [mul_div_cancel_right₀ _ (by positivity), sub_self]
      exact hε.le)
  refine split_bound hp hu low high ?_
  filter_upwards [hI,Cell.search_event hN] with ω hi hm
  have hnz : 0 ≤ d.count D (N ω) := ENNReal.toReal_nonneg
  refine ⟨mass_nonneg _ _ _,mul_nonneg (by positivity) hnz,fun hw => ?_⟩
  exact (mass_counted rd hD ((hG d).2 hd _ hm.1 hw) hd hm.1 hi).trans
    (mul_le_mul_of_nonneg_right hK hnz)

end Mass

end TetrominoDeposition.Sh.Upright.Cuts

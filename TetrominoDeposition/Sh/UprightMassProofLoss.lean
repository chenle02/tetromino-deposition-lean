/-
Le Chen. T:sh-order, I12d. P:sh-bar-exchange, B4. The early power saving and simultaneous
truncation at P₅ + 1. Adapted from Sh.CutMass.Mass. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMassProofTotal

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

lemma early (U : PriceUnits) (cap : Witness.PriceCap) (rd : Readers)
    (tails : SizeTails.{u} S) (ear : Early.{u} S)
    (hC : 2 ≤ C₀) (hc : 0 < c₀) (grad : GradientBound.{u} S C₀ c₀ C₅ P₅) :
    ∀ p ε J : ℝ, 1 ≤ p → 0 < ε → 0 < J → OnRange.{u} S C₀ c₀ fun C _ _ P N d =>
      d.a ≤ eta S * ε / 2 →
      NormBound P (fun ω => d.mass (N ω) {o | o.1 ≤ d.n ^ (1-ε)}) p (C * d.n ^ (-J)) := by
  intro p ε J hp hε hJ
  let b := (4*C₀+J)*(2*p)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨D,G,hD,hG,hg⟩ := grad
  obtain ⟨A,r,hA,hr,h₁⟩ := poly U cap tails hC hc (show 1 ≤ 2*p by linarith)
  obtain ⟨B,s,hB,_,h₂⟩ := hg b hb
  obtain ⟨M,t,hM,_,h₃⟩ := ear C₀ c₀ D ε b hC hc hD hε hb
  refine ⟨A*(B+M)^(2*p)⁻¹,max r (max s t),by positivity,hr.trans (le_max_left _ _),?_⟩
  intro d hn hd Ω _ P _ N hN ha
  simp only [max_le_iff] at hn
  obtain ⟨nr,ns,nt⟩ := hn
  have hu := h₁ d nr hd Ω P N hN
  let E := N ⁻¹' G d
  have hE : MeasurableSet E := hN.1 (hG d).1
  have he : P.real Eᶜ ≤ B*d.n^(-b) := h₂ d ns hd Ω P N hN
  obtain ⟨F,hF,hf,hf'⟩ := avoid (h₃ d nt hd ha Ω P N hN).2
  refine restricted_mass U cap hN hd
    (rare hp hd.1 hA.le (by positivity) hu (hE.inter hF).compl (combine he hf) ?_) ?_
  · unfold b
    rw [mul_div_cancel_right₀ _ (by positivity)]
    linarith
  · rintro ω ⟨hω,hω'⟩ hm
    exact early_zero rd hD ((hG d).2 hd _ hm hω) hd hm (hf' ω hω')

lemma truncate (U : PriceUnits) (cap : Witness.PriceCap) (tails : SizeTails.{u} S)
    (hC : 2 ≤ C₀) (hc : 0 < c₀) (hP : 0 < P₅)
    (grad : GradientBound.{u} S C₀ c₀ C₅ P₅) :
    ∃ b₀ : ℝ, P₅ < b₀ ∧ ∀ p J : ℝ, 1 ≤ p → 0 < J →
      OnRange.{u} S C₀ c₀ fun C _ _ P N d => ∀ L : ℝ, Real.log (2 + d.n) ^ b₀ ≤ L →
        (∀ᵐ ω ∂P, Integrable (d.removed (N ω) L) (cuts 1 d.H)) ∧
        NormBound P (fun ω => d.loss (N ω) L) p (C * d.n ^ (-J)) := by
  refine ⟨P₅+1,lt_add_one _,?_⟩
  intro p J hp hJ
  let b := (4*C₀+J)*(2*p)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨D,G,_,hG,hg⟩ := grad
  obtain ⟨A,r,hA,hr,h₁⟩ := poly U cap tails hC hc (show 1 ≤ 2*p by linarith)
  obtain ⟨B,s,hB,_,h₂⟩ := hg b hb
  obtain ⟨v,h₃⟩ := growth hP hJ
  refine ⟨A*B^(2*p)⁻¹,max r (max s v),by positivity,hr.trans (le_max_left _ _),?_⟩
  intro d hn hd Ω _ P _ N hN L hL
  simp only [max_le_iff] at hn
  obtain ⟨nr,ns,nv⟩ := hn
  have hu := h₁ d nr hd Ω P N hN
  let E := N ⁻¹' G d
  have hE : MeasurableSet E := hN.1 (hG d).1
  have he : P.real Eᶜ ≤ B*d.n^(-b) := h₂ d ns hd Ω P N hN
  obtain ⟨hR,hD,_⟩ := h₃ d.n nv
  have hl : 0 < L := by linarith
  have hb' := rare hp hd.1 hA.le hB.le hu hE.compl he (show 4*C₀ - b / (2*p) ≤ -J by
    unfold b
    rw [mul_div_cancel_right₀ _ (by positivity)]
    linarith)
  have hi := (sections U cap hN hd).mono fun _ h => h.2 L hl
  refine ⟨hi.mono fun _ h => h.1,dominated hb' (loss_meas U hN hd hl) ?_⟩
  obtain ⟨q,hq,hm⟩ := read U hN hd
  filter_upwards [hi,hm] with ω hi' hw
  rw [Real.norm_eq_abs,abs_of_nonneg hi'.2.1]
  by_cases hω : ω ∈ E
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hω),
      loss_zero hq hw ((hG d).2 hd _ hw.1 hω) hl (hD.trans hL)]
  · rw [indicator_of_mem (mem_compl hω)]
    exact hi'.2.2

end Mass

end TetrominoDeposition.Sh.Upright.Cuts

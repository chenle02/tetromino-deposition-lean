/- Le Chen. B2–B4. Moments of the total, early and discarded mass, Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Cells
public import TetrominoDeposition.Sh.CutMass.Counts

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

variable {g : ℝ → ℝ} {S : Scales} {C₀ c₀ C₅ P₅ : ℝ}
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {d : Data}

lemma restricted_mass (hr : AnchorRightSite.{u}) (hN : Clocks P N) (hd : d.Allowed S C₀ c₀)
    {p K : ℝ} {U : Set Cut} {E : Set Ω} (hU : MeasurableSet U)
    (h : Bound P (Eᶜ.indicator (fun ω => d.mass (N ω) univ)) p K)
    (hz : ∀ ω ∈ E, ∀ o ∈ U, d.contributes (N ω) o → False) :
    Bound P (fun ω => d.mass (N ω) U) p K := by
  refine dominated h (mass_meas hr hN hd hU) ?_
  filter_upwards [(joint hr hN hd).prod_left_ae,(depth_and_good hN).2] with ω hi hm
  rw [Real.norm_eq_abs, abs_of_nonneg (mass_nonneg d _ _)]
  by_cases he : ω ∈ E
  · rw [indicator_of_notMem (notMem_compl_iff.mpr he),mass_zero hm hU (hz ω he)]
  · rw [indicator_of_mem (mem_compl he)]
    exact mass_mono hi U

lemma total (hr : AnchorRightSite.{u}) (hx : AnchorVacancyBounds) (crude : Crude.{u})
    (hg : Speed.{u} g) (hs : S.Physical g) (hC : 2 ≤ C₀) (hc : 0 < c₀)
    (counts : CountsBound.{u} S C₀ c₀) (hP : 0 < P₅)
    (witness : WitnessBound.{u} S C₀ c₀ C₅ P₅) :
    ∀ p ε : ℝ, 1 ≤ p → 0 < ε → Uniform.{u} S C₀ c₀ fun C _ _ P N d =>
      (∀ᵐ ω ∂P, Integrable (d.weight (N ω)) (cuts 1 d.T)) ∧
      Bound P (fun ω => d.mass (N ω) univ) p (C * d.n ^ ε) := by
  intro p ε hp hε
  let J := (4*C₀)*(2*p)
  have hJ : 0 < J := by unfold J; positivity
  obtain ⟨A,r,hA,hr',h₁⟩ := crude g S hg hs C₀ c₀ hC hc (2*p) (by linarith)
  obtain ⟨B,s,hB,_,h₂⟩ := witness J hJ
  obtain ⟨read,hcount,_⟩ := counts (P₅+1) (by linarith)
  obtain ⟨M,t,hM,_,h₃⟩ := hcount p (ε/2) hp (by positivity)
  obtain ⟨v,h₄⟩ := growth hP (by positivity : 0 < ε/2)
  refine ⟨M+A*B^(2*p)⁻¹,max r (max s (max t v)),by positivity,hr'.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N hN d hn hd
  simp only [max_le_iff] at hn
  obtain ⟨nr,ns,nt,nv⟩ := hn
  have hI : ∀ᵐ ω ∂P, Integrable (d.weight (N ω)) (cuts 1 d.T) := (joint hr hN hd).prod_left_ae
  refine ⟨hI,?_⟩
  have hu := polynomial hd (by decide : 4 ≤ 4) hA.le (h₁ Ω P N hN d nr hd).2
  obtain ⟨E,hE,he,he'⟩ := h₂ Ω P N hN d ns hd
  have hv := h₃ Ω P N hN d nt hd
  obtain ⟨hR,hD,hK⟩ := h₄ d.n nv
  have hn' := zero_lt_one.trans_le hd.1
  have low := scale_bound hv (by positivity : 0 ≤ d.n^(ε/2))
    (show d.n^(ε/2) * (M*d.n^(ε/2)) ≤ M*d.n^ε by
      rw [mul_left_comm, ← Real.rpow_add hn', add_halves])
  have high := rare hp hd.1 hA.le hB.le hu hE.compl he
    (show 4*C₀ - J / (2*p) ≤ ε by
      unfold J
      rw [mul_div_cancel_right₀ _ (by positivity), sub_self]
      exact hε.le)
  rw [add_mul]
  refine dominated ⟨low.1.add high.1,
    (lpNorm_add_le low.1 (ENNReal.one_le_ofReal.mpr hp)).trans (add_le_add low.2 high.2)⟩
    hu.1.aestronglyMeasurable ?_
  filter_upwards [hI] with ω hi
  rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (mass_nonneg _ _ _)]
  have hnz : 0 ≤ d.count (P₅+1) (N ω) := ENNReal.toReal_nonneg
  by_cases hω : ω ∈ E
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hω),add_zero]
    obtain ⟨hm,hw⟩ := he' ω hω
    obtain ⟨_,_,hf⟩ := read d hd
    exact (mass_counted hx hd hm hw hi (hf _ hm).1 hR (slack_le hd hP hD)).trans
      (mul_le_mul_of_nonneg_right hK hnz)
  · rw [indicator_of_mem (mem_compl hω)]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) hnz)

lemma early (hr : AnchorRightSite.{u}) (crude : Crude.{u})
    (hg : Speed.{u} g) (hs : S.Physical g) (hC : 2 ≤ C₀) (hc : 0 < c₀)
    (counts : CountsBound.{u} S C₀ c₀) (hP : 0 < P₅)
    (witness : WitnessBound.{u} S C₀ c₀ C₅ P₅) :
    ∀ p ε J : ℝ, 1 ≤ p → 0 < ε → 0 < J → Uniform.{u} S C₀ c₀ fun C _ _ P N d =>
      d.a ≤ eta S * ε / 2 →
      Bound P (fun ω => d.mass (N ω) {o | o.1 ≤ d.n ^ (1-ε)}) p (C * d.n ^ (-J)) := by
  intro p ε J hp hε hJ
  let b := (4*C₀+J)*(2*p)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨A,r,hA,hr',h₁⟩ := crude g S hg hs C₀ c₀ hC hc (2*p) (by linarith)
  obtain ⟨B,s,hB,_,h₂⟩ := witness b hb
  obtain ⟨M,t,hM,_,h₃⟩ := (counts (P₅+1) (by linarith)).2.2 ε b hε hb
  obtain ⟨v,h₄⟩ := growth hP hε
  refine ⟨A*(B+M)^(2*p)⁻¹,max r (max s (max t v)),by positivity,hr'.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N hN d hn hd ha
  simp only [max_le_iff] at hn
  obtain ⟨nr,ns,nt,nv⟩ := hn
  have hu := polynomial hd (by decide : 4 ≤ 4) hA.le (h₁ Ω P N hN d nr hd).2
  obtain ⟨E,hE,he,he'⟩ := h₂ Ω P N hN d ns hd
  obtain ⟨F,hF,hf,hf'⟩ := avoid (h₃ Ω P N hN d nt hd ha)
  obtain ⟨hR,hD,_⟩ := h₄ d.n nv
  refine restricted_mass hr hN hd (measurableSet_le measurable_fst measurable_const)
    (rare hp hd.1 hA.le (by positivity) hu (hE.inter hF).compl (combine he hf) ?_) ?_
  · unfold b
    rw [mul_div_cancel_right₀ _ (by positivity)]
    linarith
  · rintro ω ⟨hω,hω'⟩ o ho h
    exact hf' ω hω' ⟨cell o,counted hR (he' ω hω).2 h (slack_le hd hP hD),
      (Int.floor_le o.1).trans ho⟩

lemma discarded (hr : AnchorRightSite.{u}) (cap : Vacancy.CapReaders) (crude : Crude.{u})
    (hg : Speed.{u} g) (hs : S.Physical g) (hC : 2 ≤ C₀) (hc : 0 < c₀)
    (hP : 0 < P₅) (witness : WitnessBound.{u} S C₀ c₀ C₅ P₅) :
    ∀ p J : ℝ, 1 ≤ p → 0 < J →
      Uniform.{u} S C₀ c₀ fun C _ _ P N d => ∀ L : ℝ, Real.log (2 + d.n) ^ (P₅+1) ≤ L →
        (∀ᵐ ω ∂P, Integrable (d.removed (N ω) L) (cuts 1 d.T)) ∧
        Bound P (fun ω => d.loss (N ω) L) p (C * d.n ^ (-J)) := by
  intro p J hp hJ
  let b := (4*C₀+J)*(2*p)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨A,r,hA,hr',h₁⟩ := crude g S hg hs C₀ c₀ hC hc (2*p) (by linarith)
  obtain ⟨B,s,hB,_,h₂⟩ := witness b hb
  obtain ⟨v,h₃⟩ := growth hP hJ
  refine ⟨A*B^(2*p)⁻¹,max r (max s v),by positivity,hr'.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N hN d hn hd L hL
  simp only [max_le_iff] at hn
  obtain ⟨nr,ns,nv⟩ := hn
  have hu := polynomial hd (by decide : 4 ≤ 4) hA.le (h₁ Ω P N hN d nr hd).2
  obtain ⟨E,hE,he,he'⟩ := h₂ Ω P N hN d ns hd
  obtain ⟨hR,hD,_⟩ := h₃ d.n nv
  have hl : 0 < L := by linarith
  have hi := removed_integrable hr cap hN hd hl
  have hb' := rare hp hd.1 hA.le hB.le hu hE.compl he (show 4*C₀ - b / (2*p) ≤ -J by
    unfold b
    rw [mul_div_cancel_right₀ _ (by positivity)]
    linarith)
  refine ⟨hi.prod_left_ae,dominated hb' hi.integral_prod_right.aestronglyMeasurable ?_⟩
  filter_upwards [hi.prod_left_ae,(joint hr hN hd).prod_left_ae,(depth_and_good hN).2]
    with ω hi' hw hm
  have h := loss_range cap hd hm hl hi' hw
  change ‖d.loss (N ω) L‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  by_cases hω : ω ∈ E
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hω),
      loss_zero cap hd hm (he' ω hω).2 hl (hD.trans hL)]
  · rw [indicator_of_mem (mem_compl hω)]
    exact h.2

end TetrominoDeposition.Sh.Cuts.Parts

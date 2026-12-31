/- Le Chen. Square A4, pass the marked moment to the original sum of hits. -/
module

public import TetrominoDeposition.Sh.AnchorTestCount.Local
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function TopologicalSpace
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorTestCount

open Graphical Shells Anchor Exchange Cuts Cuts.Parts Cuts.Parts.Supply
open Cuts.Parts.Supply.Packed
open Shells.Variables (Scales)
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {m n : Counts} {J : Set ℤ} {a b : Time} {Q : Refill.Box}

variable {d : Data} {z : Point} {r v K D : ℝ} {S : Scales}

variable {G : Point → Set Counts} {I : Finset Cut} {g : ℝ → ℝ} {B : ℝ≥0∞}

lemma success (hn : Clocks P N) (hz : Active d r z)
    (ho : WeightedOrder S d v K (6*r) (1/10) P N 2 B G) :
    9/10 ≤ P.real {ω | N ω ∈ test S d r G z} := by
  have hm : MeasurableSet {ω | N ω ∈ test S d r G z} := (test_meas ho.1 z).preimage hn.1
  have hc : P.real {ω | N ω ∈ test S d r G z}ᶜ ≤ 1/10 := by
    rw [test,ite_eq_left hz]
    exact ho.2.1 _ (translated hz)
  rw [probReal_compl_eq_one_sub hm] at hc
  linarith

lemma hits_le (hn : Clocks P N) (hr : 0 < r) (hp : Packed d S r I) :
    ∀ᵐ ω ∂P, (∑ z ∈ I, hit N (event S d v K r G z) ω) ≤
      mass (I.image (translate r)) (marked S d v K (6*r) G) (N ω) := by
  have h (z : I) : ∀ᵐ ω ∂P, N ω ∈ event S d v K r G z →
      N ω ∈ marked S d v K (6*r) G (translate r z) := by
    have hz := hp.1 z z.property
    filter_upwards [post_ae (S := S) (K := K) (v := v) hn (by positivity) (translated hz)]
      with ω he
    rintro ⟨ht,hu⟩
    rw [test,ite_eq_left hz] at ht
    exact ⟨he hu,ht⟩
  filter_upwards [ae_all_iff.mpr h] with ω hw
  rw [mass,Finset.sum_coe_sort _ (fun z =>
    (marked S d v K (6*r) G z).indicator (fun _ => (1:ℝ≥0∞)) (N ω)),
    Finset.sum_image (translate_inj r).injOn]
  refine Finset.sum_le_sum fun z hz => ?_
  unfold hit
  by_cases he : N ω ∈ event S d v K r G z
  · rw [Set.indicator_of_mem he,Set.indicator_of_mem (hw ⟨z,hz⟩ he)]
  rw [Set.indicator_of_notMem he]
  exact bot_le

lemma estimate (hn : Clocks P N) (hs : S.Physical g) (h₀ : S.t₀ ≤ r)
    (ho : WeightedOrder S d v K (6*r) (1/10) P N 2 B G)
    (hp : Packed d S r I) {f : Ω → ℝ≥0∞}
    (hf : Off N (fun i t => ∃ z ∈ I, rect d S r z i t) f) :
    (∫⁻ ω, f ω * (∑ z ∈ I, hit N (event S d v K r G z) ω)^2 ∂P) ≤
       B * ∫⁻ ω, f ω ∂P := by
  obtain ⟨F,hF,rfl,he⟩ := hf
  have hr := hs.t₀_pos.trans_le h₀
  obtain ⟨hi',hm⟩ := mesh hs hr h₀ hp
  have h := ho.2.2 _ hi' hm F (exterior hr (hs.W_pos (by positivity)) hF he)
  let E := marked S d v K (6*r) G
  have he' : ∀ z, MeasurableSet (E z) := marked_meas _ _ _ _ _ ho.1
  have mm : Measurable fun ω => mass (I.image (translate r)) E (N ω) ^ 2 :=
    ((mass_meas _ he').comp hn.1).pow_const _
  unfold Moment at h
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_withDensity_eq_lintegral_mul P (hF.comp hn.1) mm] at h
  refine le_trans (lintegral_mono_ae ?_) h
  filter_upwards [hits_le (K := K) (v := v) (G := G) hn hr hp] with ω hw
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bot_le hw _) bot_le

end TetrominoDeposition.Sh.AnchorTestCount

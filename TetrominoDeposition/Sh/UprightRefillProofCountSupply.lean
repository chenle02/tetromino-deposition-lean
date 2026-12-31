/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Pass A4 to the chosen mesh and exact offers.
Adapted from Exchange.OptionsCount. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofFailSupply
public import TetrominoDeposition.Exchange.OptionsCount
public import TetrominoDeposition.Shells.LineInput.Product

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill

open Graphical (Counts good regular ring Clocks Time)
open Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

open Cell (AxisZ)
open Exchange.CountGrid

def AtScale (μ : Measure AxisZ) (S : Scales) (v C r : ℝ) (G : Count.Centre → Set AxisZ)
    (K : ℝ≥0∞) (d : Data) : Prop :=
  ∃ E : Count.Centre → Set AxisZ,
    (∀ z, MeasurableSet (E z) ∧ ∀ X, RegularAxis X →
      (X ∈ E z ↔ Counting.Evidence v d.H (6*r) (S.B (6*r)) (S.W (6*r)) C z X (rewards d.list))) ∧
    ∀ (T : Finset (ℤ × ℤ)) (lo hi : ℝ) (F : Set ℤ) (g : AxisZ → ℝ≥0∞),
      (∀ a ∈ T, Count.Room d.H (6*r) (countCentre S r a)) →
      (∀ a ∈ T, ∀ t i, Count.InBox (6*r) (S.W (6*r)) (countCentre S r a) t i →
        t ∈ Icc lo hi ∧ i ∈ F) →
      Measurable g → OffBox lo hi F g →
      ∫⁻ X, g X * (∑ a ∈ T, (E (countCentre S r a) ∩ G (countCentre S r a)).indicator
        (fun _ => (1:ℝ≥0∞)) X) ^ 2 ∂μ ≤ K * ∫⁻ X, g X ∂μ

lemma count_supply {S : Scales} {v : ℝ → ℝ} (hS : S.Physical v)
    (hE : Counting.Estimate.{u} S (v 0)) {C : ℝ} (hC : 10 ≤ C) :
    ∃ (G : ℝ → Count.Centre → Set AxisZ) (K : ℝ≥0∞), K < ∞ ∧ ∀ᶠ r : ℝ in atTop,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        Count.Tests (clockLaw P N) (6*r) (S.W (6*r)) (1/10) (G r) ∧
          ∀ d, AtScale (clockLaw P N) S (v 0) C r (G r) K d := by
  obtain ⟨G,hG⟩ := hE C hC 2 two_pos (1/10) (by norm_num)
  obtain ⟨K,hK,hev⟩ := hG 343
  have h6 : Tendsto (fun r : ℝ => 6*r) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  refine ⟨fun r => G (6*r),K,hK,?_⟩
  filter_upwards [h6.eventually hev,eventually_ge_atTop S.t₀] with r hr' hr0 Ω _ P _ N hc
  obtain ⟨htest,hu⟩ := hr' Ω P N hc
  refine ⟨htest,fun d => ?_⟩
  let b := rewards d.list
  let st := Cell.stored N (fun _ => full)
  have := Cell.stored_prob (Mix.ZeroTails.all_sticky hc)
  let μ := (P.map st).prod (P.map st)
  have hreach : ∀ᵐ w ∂P.prod P, Counting.Reached d.H (Prod.map st st w) b :=
    (LineInput.stored_pair (Mix.ZeroTails.all_sticky hc)).mono fun _ hw =>
      Slab.attained hw.1 hw.2 d
  have hr : 0 < r := zero_lt_one.trans_le (hS.t₀_ge.trans hr0)
  have hW : 0 < S.W r := pow_pos (hS.pos r hr) 2
  have hW6 : S.W (6*r) ≤ 6*S.W r := by
    have := Exchange.width_ratio hS hr0 (show r ≤ 6*r by linarith)
    rwa [mul_div_cancel_right₀ _ hr.ne'] at this
  let U := PUnit.{u+1}
  let ν : Measure U := Measure.dirac PUnit.unit
  have hbm : Count.MeasurableRewards fun _ : AxisZ × U => b := fun j =>
    ⟨fun i => ⟨MeasurableSet.const _,measurable_const⟩,
      fun i => ⟨MeasurableSet.const _,measurable_const⟩⟩
  obtain ⟨E,hE1,hE2⟩ := hu U ν d.H (fun _ => b) hbm
  let e : AxisZ → AxisZ × U := fun X => (X,PUnit.unit)
  have he : Measurable e := measurable_id.prodMk measurable_const
  have hmap : μ.map e = μ.prod ν := (Measure.prod_dirac PUnit.unit).symm
  refine ⟨fun z => e ⁻¹' E z,fun z => ⟨he (hE1 z).1,fun X hX => (hE1 z).2 (e X) hX⟩,?_⟩
  intro T lo hi F g hroom hbox hg hgo
  let z : T → Count.Centre := fun i => countCentre S r i
  have hreach' : ∀ᵐ w ∂(P.prod P).prod ν, Counting.Reached d.H (Prod.map st st w.1) b :=
    (Measure.quasiMeasurePreserving_fst (μ := P.prod P) (ν := ν)).ae hreach
  have hread : Count.Exterior (6*r) (S.W (6*r)) z fun _ : AxisZ × U => b :=
    fun _ _ _ _ _ _ => rfl
  have hm := (hE2 T z (packed hr hW hW6 T hroom) hread hreach').1
  let Z : AxisZ → ℝ≥0∞ := fun X => (∑ a ∈ T, (e ⁻¹' E (countCentre S r a) ∩
    G (6*r) (countCentre S r a)).indicator (fun _ => (1:ℝ≥0∞)) X) ^ 2
  have hZm : Measurable Z := (Finset.measurable_sum _ fun a _ => measurable_const.indicator
    ((he (hE1 _).1).inter (htest _).1)).pow_const 2
  have hZ : ∀ X, Z X = Count.tally (G (6*r)) E z (e X) ^ 2 := fun X =>
    congrArg (· ^ 2) (Finset.sum_coe_sort T fun a => (e ⁻¹' E (countCentre S r a) ∩
      G (6*r) (countCentre S r a)).indicator (fun _ => (1:ℝ≥0∞)) X).symm
  have htm : Measurable fun w => Count.tally (G (6*r)) E z w ^ 2 :=
    (Finset.measurable_sum _ fun i _ => measurable_const.indicator
      ((hE1 _).1.inter (measurable_fst (htest _).1))).pow_const 2
  refine weight_le (Z := Z) hg (fun B hB => ?_) hZm
  let H : Set (AxisZ × U) := Prod.fst ⁻¹' (g ⁻¹' B)
  have hH : MeasurableSet H := measurable_fst (hg hB)
  have hext : Count.Exterior (6*r) (S.W (6*r)) z fun w => w ∈ H := by
    intro X X' hX hX' ho y
    have : g X = g X' := hgo X X' hX hX' fun t m hn =>
      ho t m fun i hi' => hn (hbox i i.2 t m.1 hi')
    change (g X ∈ B) = (g X' ∈ B)
    rw [this]
  have h := hm H hH hext
  rw [← hmap,Measure.restrict_map he hH,lintegral_map htm he,Measure.map_apply he hH] at h
  simp only [hZ]
  exact h

end TetrominoDeposition.Sh.Upright.Refill

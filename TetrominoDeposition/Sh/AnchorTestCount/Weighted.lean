/- Le Chen. Square A4. Weighted induction with the tests chosen before the family. Adapted from
Sh/CutMass/Packed/Orders.lean. -/
module

public import TetrominoDeposition.Sh.AnchorTestCount.Insertion
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Addition (clip)
open Shells.Variables (radius)
open scoped ENNReal NNReal
open ProbabilityTheory

variable {n m : Counts} {T : Time} {d : Data} {z w : Point} {v K D W b h L r ξ : ℝ}
  {S : Scales} {F : Finset Point} {p : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

open Shells.Count (sumBound sumBound_lt_top)

universe u

def WeightedOrder (S : Scales) (d : Data) (v K r ξ : ℝ) (P : Measure Ω) (N : Ω → Counts)
    (p : ℕ) (B : ℝ≥0∞) (G : Point → Set Counts) : Prop :=
  (∀ z, MeasurableSet (G z)) ∧
  (∀ z, Inside d r z → P.real {ω | clip d.T z r (S.W r) (N ω) ∉ G z} ≤ ξ) ∧
  ∀ F : Finset Point, (∀ z ∈ F, Inside d r z) → Loose S r F →
    ∀ f, Exterior d S r F f → Moment (P.withDensity (f ∘ N)) N (marked S d v K r G) F p B

lemma nextWeighted {B : ℝ≥0∞} {G' : Point → Set Counts}
    (hn : Clocks P N) (hr : 0 < r) (hw : 0 < S.W r)
    (prev : WeightedOrder S d v (D+6*K) r (ξ/2) P N p B G')
    (supply : ∀ z, Inside d r z → ∃ U : Set Counts, MeasurableSet U ∧
      P.real {ω | clip d.T z r (S.W r) (N ω) ∉ U} ≤ ξ/2 ∧ compareWeighted S d v K D r P N z U) :
    ∃ G, WeightedOrder S d v K r ξ P N (p+1) (sumBound p B (2*ENNReal.ofReal D) (meshCapacity K)) G := by
  have h (z : Point) : ∃ U : Set Counts, MeasurableSet U ∧ (Inside d r z →
      P.real {ω | clip d.T z r (S.W r) (N ω) ∉ U} ≤ ξ/2 ∧ compareWeighted S d v K D r P N z U) := by
    by_cases hz : Inside d r z
    · obtain ⟨U,hu,hh⟩ := supply z hz
      exact ⟨U,hu,fun _ => hh⟩
    · exact ⟨univ,MeasurableSet.univ,fun h' => (hz h').elim⟩
  choose U hU htest using h
  let G := fun z => U z ∩ G' z
  have hm (z) : MeasurableSet (G z) := (hU z).inter (prev.1 z)
  refine ⟨G,hm,?_,?_⟩
  · intro z hz
    let f := fun ω => clip d.T z r (S.W r) (N ω)
    have he : {ω | f ω ∉ G z} = {ω | f ω ∉ U z} ∪ {ω | f ω ∉ G' z} := by
      ext; simp only [G,mem_ofPred_eq,mem_inter_iff,mem_union,not_and_or]
    change P.real {ω | f ω ∉ G z} ≤ ξ
    rw [he]
    exact (measureReal_union_le _ _).trans ((add_le_add (htest z hz).1
      (prev.2.1 z hz)).trans_eq (add_halves ξ))
  · intro F hi₀ hf f he
    refine momentStep hn.1 (marked_meas _ _ _ _ _ hm) (marked_meas _ _ _ _ _ prev.1)
      (finalSet_meas S d K r) ?_ (prev.2.2 F hi₀ hf f he) ?_
    · refine (withDensity_absolutelyContinuous P (f ∘ N)).ae_le ?_
      exact (Cell.search_event hn).mono fun _ hw' => meshFinal hw'.1 hr hw hi₀ hf
    · exact fun z hz => (htest z (hi₀ z hz)).2 p G G' prev.1 (fun _ => inter_subset_right)
        inter_subset_left F hi₀ hf hz hm f he

def UniformWeightedOrder (S : Scales) (v K ξ : ℝ) (p : ℕ) : Prop :=
  ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ᶠ r : ℝ in atTop, ∀ d : Data,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∃ G, WeightedOrder S d v K r ξ P N p B G

lemma weightedOrders (ha : LocalAddition.{u}) (g : ℝ → ℝ) (S : Scales) (hg : Speed.{u} g)
    (hs : S.Physical g) (p : ℕ) (hK : 10 ≤ K) (hξ : 0 < ξ) :
    UniformWeightedOrder.{u} S (g 0) K ξ p := by
  induction p generalizing K ξ with
  | zero =>
    refine ⟨1,ENNReal.one_lt_top,Eventually.of_forall fun r d Ω _ P _ N _ =>
      ⟨fun _ => univ,fun _ => MeasurableSet.univ,fun _ _ => ?_,fun _ _ _ _ _ => ?_⟩⟩
    · simpa using hξ.le
    · simp [Moment]
  | succ p ih =>
    obtain ⟨r₀,D,_,hD,hmove⟩ := ha g S hg hs (100*K) (ξ/2) (by linarith) (half_pos hξ)
    obtain ⟨B,hB,hprev⟩ := ih (K := D+6*K) (ξ := ξ/2) (by linarith) (half_pos hξ)
    refine ⟨sumBound p B (2*ENNReal.ofReal D) (meshCapacity K),
      sumBound_lt_top _ hB (by finiteness) _,?_⟩
    filter_upwards [hprev,eventually_ge_atTop r₀,eventually_gt_atTop 0,
      Interior.sep_width hs (show (0:ℝ) < 2⁻¹ by norm_num)] with r hprev hr₀ hr hw
    have hW : 2 ≤ S.W r := by linarith only [hw]
    intro d Ω _ P _ N hn
    obtain ⟨G',hG'⟩ := hprev d Ω P N hn
    refine nextWeighted hn hr (by linarith only [hW]) hG' ?_
    intro z hz
    obtain ⟨b,h,L,_,hb,hh,hl,hL,h₀⟩ := hmove r hr₀ d.T z
      (by linarith [hz.1]) (by linarith [hz.2])
    have hx := h₀ Ω P N hn
    rw [mul_assoc 100 K] at hx
    exact oneWeighted hn hr (hs.pos r hr) hW hK hD hz hb (by linarith only [hh]) hl hL hx

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

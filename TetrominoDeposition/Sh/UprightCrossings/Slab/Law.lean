/-
Le Chen. T:sh-order, I13e–g. D1. Simultaneous comparison on the shifted upright clock.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Slab.Marks
public import TetrominoDeposition.Sh.UprightCrossings.Slab.Time
public import TetrominoDeposition.Sh.UprightCrossings.Slab.Stop
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Shells
open Cell (AxisZ Tag)
open Shells.Variables (Scales)
open Shells.Diameter (Region)
open Shells.Lines (Clock Datum Adds Agree Change Coupled Allowed)

open Graphical Addition Trace.Meet Slab

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {g : ℝ → ℝ} {q l C : ℝ} {k : ℕ}

/-- Run the search only on the stopped record. This makes the event local even
on regular axes outside the almost-sure set on which searches terminate. -/
lemma slab_law (hp : UprightPaths.{u}) (h : Clocks P N) (phys : S.Physical g)
    (hb : ∀ (e : Time) (T z y : ℝ), 1 ≤ T → 1 ≤ y →
      SlabBound.{u} e T (C * Real.exp (-y)) (CostComparison S g q l (1/8) C k e T z y)) :
    SlabLaw (pairLaw P N) S (g 0) (shape g q l) q C k := by
  intro T ht a y u hu
  have ht' := phys.t₀_ge.trans ht
  have ht₀ := zero_le_one.trans ht'
  obtain ⟨A,ha,hl,hpA,ok⟩ := hb 0 T y u ht' hu
  obtain ⟨M,hm,hr,he,hs,hg⟩ := read_clock hp h (a+T)
  let L := T.toNNReal
  have hL : (L:ℝ) = T := Real.coe_toNNReal _ ht₀
  let f := stop L ∘ M
  have hf : Measurable f := (stop_meas L).comp hm
  let E := colours a (a+T) ∩ f ⁻¹' (depthTest ∩ A)
  have hE : MeasurableSet E := (colours_meas _ _).inter ((depth_meas.inter ha).preimage hf)
  refine ⟨E,hE,?_,?_,?_⟩
  · intro X Y hx hy hxy
    have hstop : f X = f Y := by
      refine stop_eq (hr X hx) (hr Y hy) ?_
      intro i t ht
      have ht' : (t:ℝ) ≤ T := (show (t:ℝ) ≤ L from ht).trans_eq hL
      rw [he X hx,he Y hy]
      exact and_congr_right fun _ => hxy _ ⟨by change a ≤ _; linarith,
        by change _ ≤ a+T; linarith [t.coe_nonneg]⟩ _ trivial
    change (X ∈ colours a (a+T) ∧ f X ∈ depthTest ∩ A) =
      (Y ∈ colours a (a+T) ∧ f Y ∈ depthTest ∩ A)
    rw [hstop,show (X ∈ colours a (a+T)) = (Y ∈ colours a (a+T)) from
      colours_local a (a+T) _ _ hx hy hxy]
  · rw [show (pairLaw P N).real Eᶜ = _ from axis_transport h hE.compl]
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      (hpA _ _ _ hs)
    filter_upwards [hg,colours_ae h a (a+T)] with w hw hc hnot
    intro hyes
    have hreg := hw.1.1
    have hst := stop_good hw.1 L
    refine hnot ⟨hc,(depth_iff hst.1).mpr hst,?_⟩
    refine (hl _ _ hreg hst.1 ?_).mp hyes
    intro i t _ htt
    have htL : t ≤ L := by
      change (t:ℝ) ≤ (L:ℝ)
      simpa only [hL,NNReal.coe_zero,zero_add] using htt
    exact (stop_ring i htL).symm
  · intro X hx hq hxE
    obtain ⟨hc,hxD,hxA⟩ := hxE
    have hc' := (colours_iff hx).mp hc
    have hr' : regular (f X) := stop_regular (hr _ hx) L
    refine ⟨hc',Slab.compare ?_ (ok _ ((depth_iff hr').mp hxD) hxA)⟩
    intro t ht₁ ht₂ z
    have hit : ∀ i (s : Time), ring (M X) i s ↔
        -(s:ℝ) ≠ 0 ∧ Launch X (-(s:ℝ)+(a+T)) (i,true) := he X hx
    have hall := match_launch (hr _ hx) hit hc' (fun v => (hq v).2) t ht₁ ht₂ z
    rw [hall]
    have hle : t + -(a+T) ≤ 0 := by linarith
    have hu : |t + -(a+T)|.toNNReal ≤ L := by
      change (|t + -(a+T)|.toNNReal:ℝ) ≤ (L:ℝ)
      rw [hL,Real.coe_toNNReal _ (abs_nonneg _),abs_of_nonpos hle]
      linarith
    simp only [Launch,ite_eq_right hle.not_gt,Anchor.axis,Cell.storeField,Cell.fieldOf,
      Int.toNat_natCast]
    rw [Cell.stream_ring (hr X hx),Cell.stream_ring hr',show ring (f X) z.1 _ ↔ _ from
      stop_ring z.1 hu]
    rfl

end TetrominoDeposition.Sh.Upright.Crossing

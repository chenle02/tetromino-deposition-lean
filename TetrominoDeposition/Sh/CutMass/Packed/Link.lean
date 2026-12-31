/- Le Chen. A4. Read the existence of a confined connection from a countable decision script.
Adapted from Shells/Count/ReadLink. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Success
public import TetrominoDeposition.Shells.Count.ReadLinkPad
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

open Shells.Diameter
open Anchor.Probe (Entry)
open Pairs (play)
open Shells.CuttingPlanarity (cutting)

variable {d : Data} {n : Counts} {v K H W R r : ℝ} {S : Scales} {z : Point}
  {a b c : Layer} {i j : ℤ} {A : Sources}

def link (v R H : ℝ) (y : ℤ) (a b : Layer) (i j : Counts → ℤ) (n : Counts) : Prop :=
  ∃ k : Script, axis n ∈ readSet a b k ∧ k.1 = i n ∧
    (readHistory a b k (axis n)).finish = j n ∧ v*(time b-time a) - k.2.length ≤ H ∧
    ∀ t : Diameter.Probe, probe a b t (axis n) ∈ Icc a b →
      (readHistory a b k (axis n)).site (probe a b t (axis n)) ∈ siteWindow y R

lemma link_meas (v R H : ℝ) (y : ℤ) (a b : Layer)
    {i j : Counts → ℤ} (hi : Measurable i) (hj : Measurable j) :
    MeasurableSet {n | link v R H y a b i j n} := by
  refine test_exists fun k => ?_
  refine ((readSet_meas a b k).preimage axis_meas).inter
    ((measurableSet_eq_fun measurable_const hi).inter
      ((measurableSet_eq_fun ((read_finish a b k).comp axis_meas) hj).inter
        ((test_const _).inter (test_forall fun t => ?_))))
  have hm := probe_read a b t
  exact test_imp ((hm.inside a b).preimage axis_meas)
    ((Set.to_countable _).measurableSet.preimage ((read_site a b k hm).comp axis_meas))

lemma link_iff {i j : Counts → ℤ} {y : ℤ} (hn : regular n) :
    link v R H y a b i j n ↔ Connect n v R H y a b (i n) (j n) := by
  have hx := axis_regular hn
  have he (k : Script) : pay (readHistory a b k (axis n)) = (k.2.length : ℝ) := by
    simp [pay,readHistory]
  constructor
  · rintro ⟨k,hk,hi,hj,hv,h⟩
    have hp := readHistory_valid hx hk
    refine ⟨_,hp,hi,hj,by rw [he]; exact hv,?_⟩
    intro c hc
    obtain ⟨t,_,hl,hr,he',_⟩ := probe_pair hx hp.1 hp.1 hp.1.1 hc.2.1 b
    rw [← he']
    exact h t ⟨hl,hr.trans hc.2.2⟩
  · rintro ⟨p,hp,hi,hj,hv,h⟩
    obtain ⟨k,hk,rfl⟩ := (readHistory_iff hx).mp hp
    exact ⟨k,hk,hi,hj,by rw [← he]; exact hv,fun t ht => h _ ⟨probe_isLayer hp.1.1 hp.1.2.1 t _,ht⟩⟩

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

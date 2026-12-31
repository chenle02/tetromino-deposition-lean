/- Le Chen. A4. Use integer payments to pass from a dense set with endpoints to arbitrary
layers. Adapted from Shells/Count/ReadLinkPad. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Link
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

open Shells.Count (dense_before dense_after read_stay read_join)
open Shells.Free (cuts)

variable {s : ℝ} {y : ℤ}

lemma pad_to (hn : regular n) (hl : IsLayer none c) (ht : time c ∈ Icc s (s+r))
    (h : ∀ t ∈ cuts s r, Connect n v R H y a (before t) i j) :
    Connect n v R H y a c i j := by
  have hf : Continuous (fun t => v*(t-time a) - H) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const
  obtain ⟨t,hq,htc,hk⟩ := dense_before ht hf
  obtain ⟨p,hp,hi,hj,hv,hs⟩ := h t hq
  have hw : j ∈ siteWindow y R := by
    rw [← hj]
    exact hs _ ⟨hp.1.2.1,hp.1.2.2.1,le_rfl⟩
  obtain ⟨q,hq,hd,_⟩ := read_stay (axis_regular hn) (cutting _) (.inl rfl) hl htc hw
  obtain ⟨hw,hw'⟩ := read_join (J := siteWindow y R) (cutting _) ⟨hp,hi,hj⟩ hq hs hd
  refine ⟨_,hw.1,hw.2.1,hw.2.2,?_,hw'⟩
  change v*(t-time a)-pay p ≤ H at hv
  have hh : v*(t-time a)-H ≤ ((p.steps.length : ℤ) : ℝ) := by
    rw [Int.cast_natCast]; unfold pay at hv; linarith
  have hu := hk _ hh
  rw [Int.cast_natCast] at hu
  rw [pay_join]
  unfold pay
  linarith only [hu,Nat.cast_nonneg (α := ℝ) q.steps.length]

lemma pad_from (hn : regular n) (hl : IsLayer none c) (ht : time c ∈ Icc s (s+r))
    (h : ∀ t ∈ cuts s r, Connect n v R H y (after t) b i j) :
    Connect n v R H y c b i j := by
  have hf : Continuous (fun t => v*(time b-t) - H) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).sub continuous_const
  obtain ⟨t,hq,hct,hk⟩ := dense_after ht hf
  obtain ⟨p,hp,hi,hj,hv,hs⟩ := h t hq
  have hw : i ∈ siteWindow y R := by
    rw [← hi,splice_start (cutting _) hp.1]
    exact hs _ ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩
  obtain ⟨q,hq,hd,_⟩ := read_stay (axis_regular hn) (cutting _) hl (.inr (.inl rfl)) hct hw
  obtain ⟨hw,hw'⟩ := read_join (J := siteWindow y R) (cutting _) hq ⟨hp,hi,hj⟩ hd hs
  refine ⟨_,hw.1,hw.2.1,hw.2.2,?_,hw'⟩
  change v*(time b-t)-pay p ≤ H at hv
  have hh : v*(time b-t)-H ≤ ((p.steps.length : ℤ) : ℝ) := by
    rw [Int.cast_natCast]; unfold pay at hv; linarith
  have hu := hk _ hh
  rw [Int.cast_natCast] at hu
  rw [pay_join]
  unfold pay
  linarith only [hu,Nat.cast_nonneg (α := ℝ) q.steps.length]

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

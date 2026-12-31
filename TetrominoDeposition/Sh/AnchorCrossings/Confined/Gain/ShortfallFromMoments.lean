/- Le Chen. IV.1. The square full-bin shortfall on the doubled axis. Book, Chapters 16 and
20. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Shortfall.Endpoint
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Shortfall.Panel
public import TetrominoDeposition.Sh.AnchorLawsProof
public import TetrominoDeposition.Mix.Frac.ScoreLimit
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Crossing.Confined

open Graphical Shells

universe u

open ProbabilityTheory
open Slab.III2 (facts)
open Slab.III2.Plane (model)

/-- The clocks viewed from the panel's end and the bin's centre have
the initial clock law. Transfer a single measurable event before
testing the histories on the doubled axis. -/
theorem shortfallFromMoments : ShortfallFromMoments.{u} := by
  intro q9 q10 g S hg hs Ω _ P _ N hn f
  obtain ⟨δ,T,c,hδ,hT,hc,h⟩ := Shortfall.initial q9 q10 hg hs hn
  refine ⟨δ,T,c,hδ,hT,hc,?_⟩
  intro t ht a y
  let r : Time := ⟨t,(zero_lt_one.trans_le (hs.t₀_ge.trans (hT.trans ht))).le⟩
  obtain ⟨E,hE,hp,hcap⟩ := h r ht
  obtain ⟨M,hm,haxis⟩ := (model hn).window facts (a+t)
  let L := fun w => shift y (M w)
  have hl : Clocks (P.prod P) L := Anchor.shift_clocks hm y
  have hid : IdentDistrib N L P (P.prod P) :=
    ⟨hn.1.aemeasurable,hl.1.aemeasurable,Mix.Frac.clock_law hn hl⟩
  have heq : P.real (N ⁻¹' E) = (P.prod P).real (L ⁻¹' E) :=
    congrArg ENNReal.toReal (hid.measure_mem_eq hE)
  refine (hp.trans_eq heq).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [haxis,Cell.search_event hl] with w hw hgood hmem q hq hstart
  exact Shortfall.lower (t := r) (y := y) (B := S.B t) hw.1 hw.2
    (hcap (L w) hmem hgood.1) hq hstart

end TetrominoDeposition.Sh.Crossing.Confined

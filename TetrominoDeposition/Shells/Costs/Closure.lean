/-
Le Chen. The two cost bounds on a slab, P:tt-cost. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Costs.SlabEvent
public import TetrominoDeposition.Shells.Tilted.Lower

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Shells.Costs

universe u

theorem costSupply : CostSupply.{u} := by
  intro line shift joins score join tilted _ standing dual α hα v hv S hS hF hdir
    Ω _ P _ N M hm
  have h := standing α v hv S hS
  obtain ⟨-,hML,hT⟩ := tilted shift joins score α hα v hv S hS hF hdir
  have hj := join line.1 shift joins α hα S.B S.t₀ S.a S.b S.R (Tilted.ratios hS) Ω P N M hm
  dsimp only at hj
  rw [hv Ω P N M hm] at hj
  obtain ⟨hshort,-⟩ := hj hdir
  obtain ⟨B₀,hB₀,P₀,hP,hev⟩ := dual S v h
  obtain ⟨r₁,hr₁⟩ := eventually_atTop.mp hev
  refine ⟨B₀,hB₀,fun ε hε => ?_⟩
  obtain ⟨δ,r₀,hδ,-,hbox⟩ := box_costs shift joins hα h hv hF hML hT hdir hm hshort
    hε.1 (hε.2.trans (by norm_num)) hP
  obtain ⟨F,hV,hq,hsl,hmax,-⟩ := hr₁ (max r₀ r₁) (le_max_right _ _)
  obtain ⟨C,k,hC,hk,hb⟩ := hbox F B₀ (max r₀ r₁) (le_max_left _ _) hV hq hsl hmax
  obtain ⟨C',hC',hs⟩ := slab_sum hS hC hb
  refine ⟨F,C'+1,k,hV,by linarith only [hC'],hk,fun T hT a y u hu => ?_⟩
  obtain ⟨A,hA,hloc,hin,hout⟩ :=
    slab_event (w := v 0) (ε := ε) (a := a) (y := y) (k := k) hS hV hδ hT hu
  refine ⟨A,hA,hloc,?_,fun X hX _ hXA => hout X hX hXA⟩
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((hs T a y u hT hu).trans (mul_le_mul_of_nonneg_right (by linarith only [])
      (Real.exp_pos _).le))
  filter_upwards [AxisShift.quiet_pair hm a] with w hw hn hfit
  exact hn (hin _ hw.1 hfit)

end TetrominoDeposition.Shells.Costs

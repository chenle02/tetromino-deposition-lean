/-
Le Chen. III.1, Chapter 20. The change of origin follows the short case of
Shells/HistoryJoin/Closure.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Directions
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Union
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Place
import TetrominoDeposition.Shells.Tilted.Lower
import TetrominoDeposition.Mix.PathSumCount

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
namespace TetrominoDeposition.Sh.Crossing.Slab
open Graphical Shells

universe u

/-- Work with the same constants for every offset e. Shift from a time
strictly beyond the tested interval to keep all launches off the seam. -/
theorem shortJoin (hd : DirectionSupply.{u}) : ShortJoin.{u} := by
  intro g S hg hS Ω _ P _ N hn f
  have hc : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hn
  have hR := Tilted.ratios hS
  obtain ⟨c₀,C₀,t₁,F,hc₀,hC₀,hsel⟩ := III1.directions_selector (hd g S hg hS)
  obtain ⟨Θ,_,ρ,_,N',M',hm,_,hone⟩ := HistoryJoin.one_space axisShift hc
  intro D hD
  obtain ⟨C,k,hC,hk,hp⟩ := III1.tt_route_at (D := D+1) (by norm_num) hm hR hc₀ hC₀ hsel
    (by linarith)
  have ht₀ := hS.t₀_ge
  refine ⟨C+S.t₀,k,by linarith,hk,fun e z u t hu ht => ?_⟩
  have huk : 1 ≤ u^k := Real.one_le_rpow hu hk.le
  have h₀ : S.t₀ ≤ t := by nlinarith
  have h₁ : 1 ≤ t := ht₀.trans h₀
  have hBt := hR.2.2.2.2.2.1 t h₀
  let T : Time := ⟨t,by linarith⟩
  obtain ⟨j,hj,hgood⟩ := hone (e+D*t+1)
  refine (HistoryJoin.pull_bad hj ?_).trans ((hp z u T 0 hu (by
    change C * u^k ≤ t
    nlinarith)).trans ?_)
  · filter_upwards [hgood,AxisShift.quiet_pair hc 0] with w hw hquiet hbad hcon
    obtain ⟨hreg,l,hL⟩ := hw
    refine hbad fun c d x y hcl hdl h₂ h₃ h₄ h₅ hx hy => ?_
    let s : Time := ⟨e+D*t+1-time d,by linarith⟩
    let r : Time := ⟨e+D*t+1-time c,by linarith⟩
    have hpair := hcon s r x y (by change (0:ℝ) ≤ (s:ℝ); exact s.coe_nonneg)
      (by change e+D*t+1-time c ≤ 0+(D+1)*t; linarith)
      (by change t/2 ≤ (e+D*t+1-time c)-(e+D*t+1-time d); linarith)
      (by change (e+D*t+1-time c)-(e+D*t+1-time d) ≤ 2*t; linarith)
      (hx.trans (by change _ ≤ (D+1)*S.B t^2; nlinarith [sq_nonneg (S.B t)]))
      (hy.trans (by change _ ≤ (D+1)*S.B t^2; nlinarith [sq_nonneg (S.B t)]))
    apply III1.place hreg hquiet.1 hL (s := s) (r := r)
      (by change (0:ℝ) < e+D*t+1-time d; linarith) hcl hdl
      (by change time c = e+D*t+1-(e+D*t+1-time c); ring)
      (by change time d = e+D*t+1-(e+D*t+1-time d); ring)
    refine hpair.2.mono ?_
    change C * S.B t * u^k ≤ (C+S.t₀) * S.B t * u^k
    gcongr
    linarith
  · gcongr
    linarith

/-- The two conclusions use the same Q10 input. -/
theorem fromDirections : FromDirections.{u} := by
  intro hv
  have hd := directionSupply hv
  exact ⟨hd,shortJoin hd⟩

end TetrominoDeposition.Sh.Crossing.Slab

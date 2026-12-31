/- Le Chen. III.2, Chapter 20. Two-bin constants uniform in the marked realization. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Long
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

universe u

open Ring.Join

lemma two_bins (paths : Facts.{u}) {S : Scales} {g : ℝ → ℝ}
    (hg : Cuts.Speed.{u} g) (hp : S.Physical g) (hs : ShortJoin.{u})
    (ht : ∃ c C t₁ : ℝ, 0 < c ∧ 0 < C ∧ Track.{u} (g 0) S.B c C t₁) :
    TwoBins.{u} (g 0) S := by
  have hpos : 0 < S.t₀ := zero_lt_one.trans_le hp.t₀_ge
  have hR : Ratios S.B S.t₀ S.a S.b S.R :=
    ⟨hp.t₀_ge,hp.a_pos,hp.ab,hp.b_lt,hp.R_ge,fun t h => hp.pos _ (hpos.trans_le h),
      hp.mono.mono (fun _ h => hpos.trans_le h),hp.ratios⟩
  obtain ⟨Ω,m,P,hP,N,M,hN⟩ := Cell.bits_exist.{u} 1
  have hm : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hN.1
  intro D hD
  obtain ⟨C,c,ν,r₁,hC,hc,hν,h⟩ :=
    long_window paths (Plane.model hN.1) (hs g S hg hp Ω P N hN.1) hR ht hD
  exact ⟨C,c,ν,r₁,hC,hc,hν,fun _ _ _ _ _ _ h' => transfer hm h' h⟩

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

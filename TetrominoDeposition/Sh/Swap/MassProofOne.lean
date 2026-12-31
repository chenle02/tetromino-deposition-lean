/- Le Chen. J3, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Swap.MassProofRow
public import TetrominoDeposition.Sh.Swap.MassProofAlgebra

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

universe u

namespace Restore

lemma cap_pos (b : ℝ) (n : ℕ) : 0 < cap b n :=
  Real.rpow_pos_of_pos (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])) _

end Restore

namespace Supply
open Restore

set_option maxHeartbeats 800000 in
theorem oneCopy : OneCopy.{u} := by
  intro hmass hv g S hg hs c b ρ ζ a rates hr
  obtain ⟨K,_,hk⟩ := (hmass g S hg hs 4 (1/4) (by norm_num) (by norm_num)).2.2
  obtain ⟨_,_,_,htot,hearly,_,hlate⟩ := hk K le_rfl
  obtain ⟨C,H,_,_,_,hw,hl⟩ := rates.2.2.2
  obtain ⟨δ,hd,hback,_⟩ := hlate ζ (zeta hr)
  refine ⟨min 1 δ / 2,by have := lt_min zero_lt_one hd; positivity,?_⟩
  intro ε he
  obtain ⟨Z,z,_,_,hZ⟩ := htot 1 (ε/2) le_rfl (by positivity)
  obtain ⟨V,v,hv0,_,hV⟩ := htot 2 1 (by norm_num) zero_lt_one
  obtain ⟨A,x,_,_,hA⟩ := hearly 1 (ρ/8) 1 le_rfl (by linarith [hr.1.1]) zero_lt_one
  obtain ⟨B,y,_,_,hB⟩ := hback 1 le_rfl
  obtain ⟨D,r,_,_,hD⟩ := hl 1 1 le_rfl zero_lt_one
  obtain ⟨F,s,hf0,_,hF⟩ := hw 4 (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_ge_atTop 1),ht.eventually (eventually_ge_atTop z),
    ht.eventually (eventually_ge_atTop v),ht.eventually (eventually_ge_atTop x),
    ht.eventually (eventually_ge_atTop y),ht.eventually (eventually_ge_atTop r),
    ht.eventually (eventually_ge_atTop s),
    ht.eventually (Ordered.absorb_power Z (show ε/2 < ε by linarith)),
    absorb_four hd A B D (V * F ^ (2:ℝ)⁻¹),far_cutoff C (zeta hr).2]
      with n hn nz nv nx ny nr ns ht' hab hfar
  intro Ω _ P _ N hN l hl'
  let d := data n ζ a l
  have ha := Restore.allowed hs hr hn hl'
  have hpos : 0 < d.T := by
    exact_mod_cast (show (0:ℝ) < d.T from zero_lt_one.trans_le (hn.trans ha.2.1))
  have sep : Separated d.A d.right := fun i _ => (hl'.2 i).1
  obtain ⟨E,hE,hp,hgood⟩ := hF Ω P N hN d ns ha
  have hb := hB Ω P N hN d ny ha (late hs hr hn l)
  rw [div_one] at hb
  have hL := (hD Ω P N hN d nr ha (cap b n) le_rfl).2
  have hrare := far_bound hn hv0.le hf0.le (hV Ω P N hN d nv ha).2 hE.compl hp
  have hc : C * d.T ≤ d.n ^ (4:ℝ) := by
    change C * ((horizon ζ n).toNNReal:ℝ) ≤ _
    rw [hor_time hn hr.2.1.1]
    exact hfar
  rw [← entry_table hn hr.2.1.1 P N b ρ a l]
  rw [neg_div] at hab
  have hz := (hZ Ω P N hN d nz ha).2
  exact row hv hN hpos sep (cap_pos b n) hc (fun ω hω => (hgood ω hω).2)
    ⟨hz.1,hz.2.trans ht'⟩ (hA Ω P N hN d nx ha (early hs hr)) hb hL hrare hab

end Supply

end TetrominoDeposition.Sh.Swap

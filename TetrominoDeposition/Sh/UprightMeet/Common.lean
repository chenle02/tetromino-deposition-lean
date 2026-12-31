/-
Le Chen. T:sh-order, I10i, P:sh-bar-count V.2 and V.4. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.Budget
public import TetrominoDeposition.Sh.UprightMeet.ScaleWindow
public import TetrominoDeposition.Sh.UprightMeet.RallyTogether
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Graphical Shells Shells.Variables

universe u

open Selected.Rally (band_list window)
open Diameter (slab)

lemma common (hp : UprightPaths.{u}) {S : Scales} {g : ℝ → ℝ} (hs : S.Physical g)
    (hsup : SupportBounds S g) (hcost : SlabCosts.{u} S g)
    (ho : Intervals.{u} S (g 0)) (hf : Frequent.{u} S) : Common.{u} S := by
  intro κ hk
  obtain ⟨θ,c,D,hθ,hc,hD,hm⟩ :=
    hf 2 (κ/2) one_le_two ⟨half_pos hk.1,by linarith only [hk.2]⟩
  obtain ⟨C,p,P,hC,_,_,_,ha⟩ := ho 1 le_rfl
  obtain ⟨q,l,C',k,hq,hC',_,hb⟩ := hcost (1/8) (by constructor <;> norm_num)
  obtain ⟨δ,C'',m,hδ,hd,hC'',he⟩ := allowance hs hsup hq
  obtain ⟨ε,hε,hw⟩ := scale_window hs hk hδ hC hC' hC'' p P k m
  have hr := tendsto_rpow_atTop (show 0 < 1-κ by linarith only [hk.2])
  refine ⟨ε,min c 3,D+1,hε,lt_min hc (by norm_num),by positivity,?_⟩
  filter_upwards [hw,window hs hk hθ,hr.eventually he,hm,eventually_ge_atTop (C+C')]
    with T hw' ht hshape hm' hT'
  obtain ⟨hT,_,_,hfits,hspan,_⟩ := ht
  obtain ⟨hs₀,hst,hW,hlog,hscale,_,hcone,hfit⟩ := hw'
  have ht₀ := zero_lt_one.trans_le hT
  let r := T^(1-κ)
  let L := S.B (T^(1-κ/2))
  let A := C * (4*Real.log T + Real.log (2+T/r) + Real.log (2+1))^p
  have hfit' : Fits S C' C'' T r A (L - T^ε) k m := hfit
  obtain ⟨U,_,_,hu,hok⟩ := ha 0 T 0 _ (hs₀.trans hst) hlog
  obtain ⟨V,_,_,hv,hok'⟩ := hb 0 T 0 _ hT hlog
  obtain ⟨j,hj,site,hband⟩ := band_list (W := S.W r) (sq_nonneg _)
  have hsite : ∀ i, |(site i:ℝ)| ≤ T^(2:ℝ) := by
    intro i
    have hi : |(site i:ℝ)-0| ≤ S.W r := hband.1 i
    rw [sub_zero] at hi
    exact hi.trans hfits
  intro Ω _ μ _ N hN
  obtain ⟨M,hM,hmatch⟩ := slab_sample hp T hN
  have badU := hu _ _ M hM
  have badV := hv _ _ M hM
  have badF := hm' j hj site hsite (fun _ => 0) Ω μ N hN
  have hbad := (measureReal_union_le _ _).trans (add_le_add badU badV)
  rw [← add_mul] at hbad
  refine le_trans ?_ (((measureReal_union_le _ _).trans (add_le_add badF hbad)).trans
    (noise hD hT hT'))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hmatch,axis_support hN] with w hgood hsup'
  intro hwbad
  by_contra h
  have hF : MeetsOften T (T^(1-θ)) L site (fun _ => 0) (sample N w) :=
    Classical.byContradiction fun ne => h (.inl ne)
  have hU : M w ∈ U := Classical.byContradiction fun ne => h (.inr (.inl ne))
  have hV : M w ∈ V := Classical.byContradiction fun ne => h (.inr (.inr ne))
  have he' : ∀ x : ℤ, |(x:ℝ)| ≤ S.W r →
      EntryBounds S (g 0) r 1 A (M w) (before (-T)) (after 0) x none := by
    intro x hx
    exact whole_entry ht₀ le_rfl hs₀ hst hscale (hok _ hgood.1 hU)
      ((hx.trans hW).trans_eq (one_mul _).symm)
  have hjoin := connector (zero_lt_one.trans_le (hs.t₀_ge.trans hs₀)) hst hd
    hcone hfit' hshape (hok' _ hgood.1 hV)
  obtain ⟨G,hG,hgap⟩ := oscillation hs hs₀ hst hgood.2 he' hjoin
  exact hwbad (together hsup'.1 hsup'.2 ht₀ hspan (Real.rpow_nonneg ht₀.le ε)
    hG hgap hband hF)

end TetrominoDeposition.Sh.Upright.Trace.Meet

/- Le Chen. J3-C. A polynomial saving for the bulk signed integral, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Swap.Selection.Blocks
public import TetrominoDeposition.Sh.Swap.Selection.Survival
public import TetrominoDeposition.Ordered.Threshold

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Supply

open Ordered

/-- The loss exponent for restoration and the exponent from creation
are fixed before tuning the selection. No list depends on the clocks. -/
theorem selection : Selection := by
  intro B M g hp hM hg hU hb₀ hr _ hcreate δ hδ
  obtain ⟨_,p,C,K,c₀,b,_,hpos,hC,hK,hc,hb,hsep,hlarge⟩ := hcreate
  let L := slope B.ρ / 2
  let H := 2 * slope B.ρ
  let d := min δ c₀
  have hd : 0 < d := lt_min hδ hc
  have hs := slope_pos hr.1
  have hq := half_pos hpos.1
  obtain ⟨θ,ht,hk,htH,γ,hγ,hγd,hγL⟩ := tuning (L := L) (H := H)
    (by unfold L; positivity) (by unfold H; positivity) hb hC hq hd
  refine ⟨γ,hγ,hγd.trans (min_le_left _ _),?_⟩
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log (2+(n:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ hn)
  have hcost : -c₀ < -d/2 := by linarith [show d ≤ c₀ from min_le_right _ _]
  filter_upwards [hlarge,hn.eventually_ge_atTop 1,hlog.eventually_ge_atTop 1,
    hn.eventually (large_count hr.1 hr.2 b),hn.eventually (absorb_power K hcost)]
    with n hn' h₁ h₂ hcount hsmall
  obtain ⟨A,m,κ,hκ,c,_,hchange,_,hl⟩ := hn'
  intro l t ha hreg htotal
  by_cases hz : t.volume univ = 0
  · have he : t.volume = 0 := Measure.measure_univ_eq_zero.mp hz
    have he' : t.law = 0 := by simp [Trial.law,jointLaw,he]
    rw [he',integral_zero_measure,abs_zero]
    positivity
  obtain ⟨hdens,_,htry⟩ := hl l ha
  have hL : 1 ≤ t.L := Real.one_le_rpow h₂ hb₀.le
  obtain ⟨D,U,he,hB⟩ := make_blocks (t := t) hM hg hp hU hL hreg hz
    hb hsep hcount.1 hpos.1 hchange hdens htry
  have hZ : 0 ≤ K * (n:ℝ)^(-c₀) := by positivity
  have hZ' : K * (n:ℝ)^(-c₀) ≤ 7 * (n:ℝ)^(-d/2) := by linarith
  have hpow := boost h₁ hcount.2.2 ht htH b
  have hexp := saving h₁ hcount.2.1 hb hcount.1 ht hγL
  exact (signed_bound (t := t) hM hreg hb (div_pos hC hq) ht hk hZ he htotal hB).trans
    (bulk_bound h₁ hγ hγd ht (by positivity) le_rfl hZ' hpow hexp)

end Supply

end TetrominoDeposition.Sh.Swap

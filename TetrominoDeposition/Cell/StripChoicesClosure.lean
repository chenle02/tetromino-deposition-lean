/-
Le Chen. Choose a common level and obtain all the energy comparisons. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripChoicesSteps

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

open StripChoices

theorem stripChoices : StripChoices := by
  intro α hα ρ _ hc v a c ha hc' hx hy
  obtain ⟨D,hD,hsel⟩ := StripChoices.select α hα ρ hc a c ha hc' hx hy
  obtain ⟨C₀,hC₀,hpart⟩ := partitionRanges α hα Film ρ frames flags hc a c ha hc' hx hy
  obtain ⟨C,hC,hdiv⟩ := stripDivision D C₀ hD hC₀
  have hv := cell_convex hc
  have he := cell_even hc
  have high : ∀ᶠ H : ℕ in atTop, 2040000 ≤ (H:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  refine ⟨D,C,hD,hC,?_⟩
  filter_upwards [high,tendsto_natCast_atTop_atTop.eventually hsel,
    tendsto_natCast_atTop_atTop.eventually hpart,
    tendsto_natCast_atTop_atTop.eventually hdiv] with H hH sel part div
  intro A q N j
  filter_upwards [sel,part,range_cutoff v a (periodRatio H)] with X h₁ h₂ ht
  intro T hT K ζ hk hz hz' h hu u hw hs F B m hm hf
  subst X
  obtain ⟨b,z,r,hr,hl,wit⟩ := h₁ T rfl K ζ hk hz hz' hu u hw hs m hm hf
  let S := fun t : Time => heightScale h v a u t r
  let W := fun t : Time => widthScale h v a u t r
  have sc := ramp_scales hv he hH hk hz hz' ht hr
  have hπ : 0 < r^(-q) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hr.2.2.1) _
  have hν : ∀ x, v u + leftRate v u * (x-u) ≤ v x := by
    intro x
    linarith only [left_support hv u x]
  have rg : Ranges ρ T v a u C₀ A (periodRatio H) (r^(-q)) S W := by
    intro l hL i hi hi'
    have hp := (h₂ K ζ hk hz hz' hu u r hr l hL).2 (leftRate v u) hν i hi
    rw [hi'] at hp
    exact hp ⟨le_rfl,by linarith [T.coe_nonneg]⟩
  refine ⟨b,z,r,hr,sc.main,hπ,hl,wit.mom,?_⟩
  exact steps hc hH hD hπ div sc rg wit
    (fun _ hL => widths hv he hH hk hz hz' ht hr hL)

end TetrominoDeposition.Cell

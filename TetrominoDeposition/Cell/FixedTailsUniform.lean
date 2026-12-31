/-
Le Chen. First tails and fixed scale estimates on the line. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedTailsCommon

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedTails

universe u

lemma uniform_bounds {α : unitInterval} (hα : 0 < (α:ℝ)) (ha : PhysicalAllowance.{u} α)
    (hf : FirstFlatTails.{u} α) {B : ℝ → ℝ} (hts : FixedTests.{u} α B) :
    ∃ t₀ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
        Uniform P N M (velocity P N (marks ∘ M) 0) B t₀ C c := by
  obtain ⟨η,A,c,C,hη,_,hc,hC,H⟩ := ha
  obtain ⟨ε,b,D,hε,hb,hD,F⟩ := hf
  obtain ⟨L,t₀,hL,T⟩ := hts (min η ε) (lt_min hη hε)
  have hL₀ : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hd := Real.sqrt_pos.mpr hα
  let R := max C D
  let a := min c b
  have hR : 0 < R := hC.trans_le (le_max_left _ _)
  have ha' : 0 < a := lt_min hc hb
  refine ⟨t₀,max R (2*Real.exp a),a/L,by positivity,div_pos ha' hL₀,?_⟩
  intro Ω _ P _ N M hm
  have tests := T Ω P N M hm
  constructor
  · intro t ht z u _
    refine rescale hL₀ ha' (measureReal_le_one.trans (by norm_num)) ?_
    intro hu
    have hu' := (one_le_div hL₀).mpr hu
    obtain ⟨ht',hB,hd',K,hk,hk',hk₁,htest⟩ := tests t ht
    have hh := mul_pos hd (one_div_pos.mpr hB)
    have he := ((H Ω P N M hm t (1/B t) K ht' hh hd' hk₁
      (increase (min_le_left _ _) htest)).2 (u/L) hu').1
    exact (interval_le hB hL₀ hk hk' hu' (by positivity) he).trans
      (weaken hC (le_max_left _ _) (min_le_left _ _) hu')
  · intro t ht s hs y u _
    refine rescale hL₀ ha' (risk_two _ _ _ _ _) ?_
    intro hu
    have hu' := (one_le_div hL₀).mpr hu
    obtain ⟨ht',hB,hd',K,hk,hk',hk₁,htest⟩ := tests t ht
    have hh := mul_pos hd (one_div_pos.mpr hB)
    have he := F Ω P N M hm t (1/B t) K ht' hh hd' hk₁
      (increase (min_le_right _ _) htest) s hs y (u/L) hu'
    exact (flat_le hB hL₀ hk' hu').trans (he.trans
      (weaken hD (le_max_right _ _) (min_le_right _ _) hu'))

end FixedTails

end TetrominoDeposition.Cell

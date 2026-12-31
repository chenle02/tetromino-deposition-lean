/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.ScoreSelection
public import TetrominoDeposition.Cell.ResampleAndTranslateClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem medianRamps : MedianRamps.{v} := by
  intro α hα Ω _ P _ N M hc v a c ha hc' ha' hm
  obtain ⟨D,hD,hd⟩ := resampleAndTranslate α hα Ω P N M hc a c ha hc' ha' hm
  have hv := cell_convex hc
  have he := cell_even hc
  refine ⟨rampCost D,by linarith [(ramp_cost hD).1],?_⟩
  filter_upwards [hd,base_eventually D,eventually_ge_atTop (2040000:ℝ)] with B hb hA hB
  intro A R q
  have hq : 100 ≤ q := le_trans (by norm_num : (100:ℝ) ≤ 204000)
    (high_power (by linarith : 204000 ≤ B) (j:=10) (by decide))
  have hp : 0 < B := by linarith
  have hδ : 0 < 1/B^4 := by positivity
  obtain ⟨D',hD',hu⟩ := score_power_tail hc hα ha hδ (by linarith : 0 < 4*q)
  filter_upwards [hb,range_cutoff v a R,
    (tendsto_rpow_atTop hδ).eventually_ge_atTop (3*A*(4+2*D'))] with X hx ht ht'
  intro T hT K ζ hK hz hz' H hk w hw hh U F E m hmed hl
  subst X
  have ho := range_order hB hK hz hz'
  have hf : AEMeasurable F P := (record_law hc hc T w).aemeasurable_fst
  obtain ⟨b,z,r,hr,hs,hl'⟩ := score_selection (c:=(T:ℝ)*v w)
    ho.valid hv he hw ht.time hq ho.big hD' ht' hf hmed
    (hk.2 T ht.time w hw 0) hh hl (hu T ht.time w hw 0)
  have hy := ramp_scales hv he hB hK hz hz' ht hr
  obtain ⟨h₁,h₂,h₃⟩ := chosen_facts hs hl' hq hr.2.2.1 hy.main hD
  obtain ⟨h₄,h₅⟩ := hx T rfl K ζ hK hz hz' hk w r hr
  have h : RampBundle α P N M T w D A R b m z q r
      (fun t => heightScale H v a w t r) (fun t => widthScale H v a w t r) :=
    ⟨hc,hD,hA,ho.base_le,hy,h₁,h₄,h₅⟩
  refine ⟨b,z,r,hr,h₂,h₃,h.changed,?_⟩
  intro s l d h₆ h₇ h₈ j hj ht₀ k hk₀
  exact h.moved h₆ h₇ h₈ hj ht₀ hk₀

end TetrominoDeposition.Cell

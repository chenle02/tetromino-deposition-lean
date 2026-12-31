/-
Le Chen. Uniform moment inputs for line shortfall. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.ShortfallSupplyMoment
public import TetrominoDeposition.Cell.FixedVarianceClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

open ShortfallSupply

universe u

/-- One set of witnesses for all three shortfall estimates. -/
theorem shortfallSupply : ShortfallSupply.{u} := by
  intro α v B hα hl hd ht hf
  obtain ⟨c,C,t₀,hc,hC,ht₀,hs⟩ := fixedVariance.{u} α v B hα hl hd ht
  obtain ⟨K,hK⟩ := hf
  obtain ⟨A,_,ha⟩ := (spatialOscillation.{u}).1 K 4 (by norm_num)
  refine ⟨hl,c,max C A,t₀,hc,hC.trans_le (le_max_left _ _),?_⟩
  intro Ω _ P _ N M hm _ t htime y
  obtain ⟨hi,hlo,hj,hup⟩ := (hs Ω P N M hm).1 t htime y
  refine ⟨hi,hlo,hj,hup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (sq_nonneg _)),?_⟩
  intro n hn
  have h := ha Ω P _ (hK Ω P N M hm t (ht₀.trans htime)) n hn y
  obtain ⟨hu,h4⟩ := fourth h
  exact ⟨hu,h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

end TetrominoDeposition.Cell

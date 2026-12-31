/-
Le Chen. T:tt-order in every universe. The reference solution gives the constants. Its
one-site law transfers both square integrability and variance to each flat solution.
-/
module

public import TetrominoDeposition.Endgame.LineOrderTarget
public import TetrominoDeposition.Endgame.MainTheorems
public import TetrominoDeposition.Cell.LawClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Endgame

universe u

/-- The flat height variance on the line at every fixed positive fraction. -/
theorem lineOrder : LineOrder.{u} := by
  intro α hα
  obtain ⟨⟨S, _, Q, hQ, M, D, hm⟩, solve, common, -⟩ := tt_order α hα
  obtain ⟨G, hG⟩ := solve S Q M D hm
  obtain ⟨c, C, s, hc, hcC, hs, bounds⟩ := common
  obtain ⟨existsInputs, existsFlat⟩ := flat_exists.{u} α
  refine ⟨existsInputs, c, C, s, hc, hcC, hs, ?_⟩
  intro Ω _ P _ N B hn
  refine ⟨existsFlat Ω P N B hn, ?_⟩
  intro H hH t ht
  have joint := ((Cell.lawTransfer α S Q M D hm Ω P N B hn 0).2 G H hG hH).1
  have ev : Measurable (fun z : (Graphical.Counts × Cell.Bits) × Cell.Heights =>
      (z.2 0 t.toNNReal : ℝ)) :=
    (measurable_of_countable (fun x : ℕ => (x : ℝ))).comp measurable_snd.eval.eval
  have law : IdentDistrib (fun ω => (G ω 0 t.toNNReal : ℝ))
      (fun ω => (H ω 0 t.toNNReal : ℝ)) Q P := by
    simpa only [Function.comp_def, Graphical.shift, add_zero] using joint.comp ev
  obtain ⟨hmem, hvar⟩ := bounds S Q M D hm G hG t ht
  refine ⟨law.memLp_snd hmem, ?_⟩
  rw [← law.variance_eq]
  exact hvar

end TetrominoDeposition.Endgame

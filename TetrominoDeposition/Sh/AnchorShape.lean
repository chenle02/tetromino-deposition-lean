/-
Le Chen. T:sh-order. The speed claims of E1 of P:sh-equilibrium. Book, Chapter
20. Q0 is proved in `Sh.anchorLayer`, so no hypothesis is left.
-/
module

public import TetrominoDeposition.Sh.AnchorProof
public import TetrominoDeposition.Sh.AnchorSpeed

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- The speed claims of E1, from Q0. -/
theorem anchorSpeedShape (hA : AnchorLayer.{u}) : AnchorSpeedShape.{u} := by
  obtain ⟨g, hg, hc, he, hl, hb⟩ := hA.2.2.2.2.2.2.2 1 ⟨zero_lt_one, le_rfl⟩
  refine ⟨g, fun Ω _ P _ N hN => ⟨funext (speed_eq hA hN hg), score_int hA hN,
    fun t u => mean_le hA hN hg t u, fun u => (hg Ω P N hN .output 0 u).2, he, hc, hl,
    fun u => (le_max_right _ _).trans (hb u).1⟩⟩

/-- **The speed claims of E1.** -/
theorem anchorSpeeds : AnchorSpeedShape.{u} := anchorSpeedShape anchorLayer

end TetrominoDeposition.Sh

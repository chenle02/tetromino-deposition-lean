/-
Le Chen. A score from one slope, read at the site 0, is one value of a score field on the same
space and the same clocks, at every sticky fraction in [0,1]. `ScoreLimits` speaks of score
fields and the clauses of T:mix-order speak of one score; this lemma joins them. Book,
Chapter 14, E:power-score. No hypothesis beyond the score itself.
-/
module

public import TetrominoDeposition.Mix.FractionLimitTarget
import TetrominoDeposition.Mix.SpeedBridge
import TetrominoDeposition.Mix.ZeroShape

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Mix.FractionZero

/-- **A score extends to a score field.** The heights of the score are kept at its slope u, and at
every other slope any version of the heights on the same clocks is taken. -/
theorem score_field {S : Type*} [MeasurableSpace S] {α : unitInterval} {u : ℝ} {P : Measure S}
    [IsProbabilityMeasure P] {G : S → ℝ≥0 → ℝ} (h : IsScore α u P G) :
    ∃ K, IsScoreField α P K ∧ ∀ ω s, K ω u 0 s = G ω s := by
  rcases h with ⟨ha, N, B, H, hm, hH, e⟩ | ⟨ha, N, W, H, hb, hH, e⟩
  · choose L hL using fun v : ℝ => SpeedBridge.line_heights hm (v / √(α : ℝ))
    refine ⟨_, .inl ⟨ha, N, B, Function.update L u H, hm, ?_, fun _ _ _ _ => rfl⟩, fun ω s => ?_⟩
    · exact (Function.forall_update_iff L fun v K => LineHeights P N B (v / √(α : ℝ)) K).2
        ⟨hH, fun v _ => (hL v).1⟩
    · simp [e]
  · choose L hL using fun v : ℝ => ZeroShape.heights_exist hb v
    refine ⟨_, .inr ⟨ha, N, W, Function.update L u H, hb, ?_, fun _ _ _ _ => rfl⟩, fun ω s => ?_⟩
    · exact (Function.forall_update_iff L fun v K => BrownianHeights P N W v K).2
        ⟨hH, fun v _ => hL v⟩
    · simp [e]

end TetrominoDeposition.Mix.FractionZero

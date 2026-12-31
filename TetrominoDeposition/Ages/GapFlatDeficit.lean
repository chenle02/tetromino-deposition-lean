/-
Le Chen. A uniform flat mean deficit at the chosen hits. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapFlatNegative
public import TetrominoDeposition.Ages.GapFlatUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
lemma flat_mean (n : ℕ) :
    (∫ ω, max (Y.flat n ω) 0 ∂X.law) =
      X.mean (Y.time n) 0 - Y.time n*X.speed 0 +
      ∫ ω, X.shortfall 0 (Y.time n) ω ∂X.law := by
  have he : (fun ω => max (Y.flat n ω) 0) =
      (fun ω => Y.flat n ω + X.shortfall 0 (Y.time n) ω) := by
    funext ω
    unfold flat shortfall
    rw [add_max,add_zero,sub_add_sub_cancel,sub_self,max_comm]
  rw [he,integral_add (Y.flat_integrable G n) (X.flat_shortfall_integrable G.line _)]
  unfold flat
  rw [integral_sub (X.score_integrable G.line _ _ _ _) (integrable_const _),
    integral_const,probReal_univ,one_smul]
  rfl

include G in
lemma flat_deficit {β : ℝ} (hb : 0 < β) (hp : Y.Penalty β) :
    ∀ᶠ n in atTop, X.mean (Y.time n) 0 ≤ Y.time n*X.speed 0 - (1/16)*Y.B n := by
  obtain ⟨C,hC,hu⟩ := Y.flat_second G
  have hδ : 0 < 4*(1/(112*C))^2 := by positivity
  filter_upwards [Y.flat_upper G hb hp hδ,
    (Y.B_grow G).eventually (eventually_ge_atTop 2)] with n hn hB
  have hm := gap_part hC (G.B_pos (Y.one n)) (Y.flat_integrable G n) (hu n).1 (hu n).2 hn
  rw [Y.flat_mean G n] at hm
  linarith only [hm,Y.short_large G n hB]

end GapRow

end Diagram

end TetrominoDeposition.Ages

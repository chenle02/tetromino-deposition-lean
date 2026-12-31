/-
Le Chen. The hit fluctuation forces a flat shortfall with positive probability. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.GapFlatMoment
public import TetrominoDeposition.Ages.GapFlatPart
public import TetrominoDeposition.Ages.FlatFluct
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
lemma short_large (n : ℕ) (hb : 2 ≤ Y.B n) :
    Y.B n/4 ≤ ∫ ω, X.shortfall 0 (Y.time n) ω ∂X.law := by
  have hu := G.zero_band.trans (le_add_of_nonneg_right zero_le_one)
  have hs := flat_fluct_short G.line
    (((G.scores.1 0 hu).1 _ (zero_le_one.trans (Y.one n))).2.1)
  have hr : Y.B n = 1 + X.fluct (Y.time n) 0 := Y.record n
  linarith only [hr,hb,hs]

include G in
lemma flat_negative :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop,
      d ≤ X.law.real {ω | X.score 0 (Y.time n) 0 0 ω < Y.time n*X.speed 0 - (1/8)*Y.B n} := by
  obtain ⟨C,hC,hu⟩ := Y.flat_second G
  refine ⟨4*(1/(112*C))^2,by positivity,?_⟩
  filter_upwards [(Y.B_grow G).eventually (eventually_ge_atTop 2)] with n hn
  refine le_of_not_gt fun h => ?_
  have hi : Integrable (fun ω => (-Y.flat n ω)^2) X.law := by
    simpa only [neg_sq] using (hu n).1
  have he : (∫ ω, (-Y.flat n ω)^2 ∂X.law) ≤ (C*Y.B n)^2 := by
    simpa only [neg_sq] using (hu n).2
  have hp : X.law.real {ω | (1/8)*Y.B n < -Y.flat n ω} ≤ 4*(1/(112*C))^2 := by
    refine le_trans (measureReal_mono ?_) h.le
    intro ω hω
    change (1/8)*Y.B n < -(X.score 0 (Y.time n) 0 0 ω - Y.time n*X.speed 0) at hω
    rw [neg_sub] at hω
    exact lt_sub_comm.mp hω
  have h₁ := gap_part hC (G.B_pos (Y.one n)) (Y.flat_integrable G n).neg hi he hp
  simp only [Pi.neg_apply,flat,neg_sub] at h₁
  have h₂ := Y.short_large G n hn
  unfold shortfall at h₂
  linarith only [h₁,h₂,hn]

end GapRow

end Diagram

end TetrominoDeposition.Ages

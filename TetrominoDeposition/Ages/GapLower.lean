/-
Le Chen. The negative stationary current is small on the record scale. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapLowerFiber
public import TetrominoDeposition.Ages.GapRich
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
lemma gain_lower (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, (ν.prod X.law).real {z | Y.gain n z < -(ε*Y.B n)} ≤ δ := by
  have hν := G.limit.1
  let η := min (min (ε/4) (δ/8)) (1/4)
  have hη : 0 < η := by unfold η; positivity
  have hη₀ : η ≤ 1/4 := min_le_right _ _
  have hη₁ : η ≤ ε/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη₂ : η ≤ δ/8 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨A,hA,hr⟩ := G.rich hη
  have ha := zero_lt_one.trans_le hA
  filter_upwards [Y.point_small hA hη hη G,Y.test_prob G hA hη (div_pos hη ha)
    hη (div_le_self hη.le hA)] with n hp ht
  have hu : X.law.real (Y.richEvent n A η true ∩ Y.richEvent n A η false)ᶜ ≤ 2*η := by
    rw [compl_inter,two_mul]
    exact (measureReal_union_le _ _).trans
      (add_le_add (hr _ (Y.one n) true) (hr _ (Y.one n) false))
  have hv : (ν.prod X.law).real (Y.lowTest n A η) ≤ 2*η + 2*η := by
    refine fiber_upper (by linarith only [hη₀]) (by positivity) hu
      (Y.lowTest_measurable _ _ _).nullMeasurableSet ?_
    filter_upwards [G.kernel.1] with ω hω
    exact Y.low_fiber G hω.1 hω.2 hA hp
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hv ht).trans (by linarith only [hη₂,hη])))
  intro z hz
  by_cases hb : z ∈ Y.testBad n A η (η/A)
  · exact Or.inr hb
  exact Or.inl ⟨lt_of_lt_of_le hz (neg_le_neg (mul_le_mul_of_nonneg_right
    (show 4*η ≤ ε by linarith only [hη₁]) (G.B_pos (Y.one n)).le)),hb⟩

end GapRow

end Diagram

end TetrominoDeposition.Ages

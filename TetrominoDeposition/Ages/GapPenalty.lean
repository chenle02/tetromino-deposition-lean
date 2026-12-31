/-
Le Chen. A uniform displacement penalty for every fresh slab. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapPenaltyFiber
public import TetrominoDeposition.Ages.GapUpper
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
lemma penalty {β : ℝ} (hb : 0 < β)
    (hs : ∀ᶠ n in atTop, 2*β ≤ ν.real {P | β < |Y.S n P|}) : Y.Penalty β := by
  have hν := G.limit.1
  intro A hA ε he δ hd
  have ha := zero_lt_one.trans_le hA
  let η := δ*β/12
  let r := min (ε/4/A) η
  have hη : 0 < η := by unfold η; positivity
  have hr : 0 < r := by unfold r; positivity
  have hrA : r*A ≤ ε/4 := (le_div_iff₀ ha).mp (min_le_left _ _)
  have he' : 0 < ε/4 := by positivity
  filter_upwards [hs,Y.test_prob G hA he' hr hη (min_le_right _ _),
    Y.gain_upper G he' hη,Y.point_small hA he' (half_pos hb) G] with n hs' ht hu hp
  obtain ⟨pos,hpos⟩ := Y.sign_exists hs'
  have hc : (ν.prod X.law).real (Y.costly n A ε r) ≤ 2*η+η :=
    (measureReal_union_le _ _).trans (add_le_add ht hu)
  have h := (Y.penalty_cost G hb hpos hrA hp).trans hc
  intro a ha'
  refine (gap_signs_bound G.kernel ha' (zero_le_one.trans (Y.one n)) (A*Y.W n)
    (Y.penaltyLevel n β ε) pos).trans ?_
  apply le_of_mul_le_mul_left _ hb
  change β * (2 * X.law.real (Signs.signed X 0 (Y.time n) (A*Y.W n)
    (Y.penaltyLevel n β ε) pos)) ≤ β * δ
  unfold η at h
  linarith only [h]

end GapRow

end Diagram

end TetrominoDeposition.Ages

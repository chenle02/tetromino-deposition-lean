/-
Le Chen. Integer rounding at the first level. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SteerPlan
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a M H k K cap u θ r D w γ : ℝ} {i : ℕ} {P : SteerPlan a M H k K cap}

lemma reach_round (hp : X.Reach P u θ 0 r D w) (hw : 1 ≤ w) :
    ∃ t ∈ Icc 0 (P.C*steerSeries θ 0*(r+D)), ∃ B ∈ Icc 0 (P.C*steerSeries θ 0*D),
      ∃ j : ℤ, ∀ x : ℤ, |(x:ℝ)-j| ≤ w → X.law.real (X.failure 0 t u B x 0) ≤ 1/8 := by
  obtain ⟨t,ht,B,hB,m,hm⟩ := hp
  refine ⟨t,ht,B,hB,⌊m⌋,fun x hx => (hm x ?_).trans_eq (by norm_num [steerRisk])⟩
  have he : |((⌊m⌋:ℤ):ℝ)-m| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [Int.lt_floor_add_one m],by linarith only [Int.floor_le m]⟩
  refine (abs_sub_le _ ((⌊m⌋:ℤ):ℝ) _).trans ((add_le_add hx he).trans ?_)
  linarith only [hw,mul_le_mul_of_nonneg_right (P.count 0) (zero_le_one.trans hw)]

end Diagram

end TetrominoDeposition.Ages

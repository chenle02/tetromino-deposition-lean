/-
Le Chen. Join strict exceedances and compare neighbouring quantiles. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.JoinLaw
public import TetrominoDeposition.Ages.TypicalDrift
public import TetrominoDeposition.Ages.ScoreReflect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a w δ p q : ℝ}

/-- Use strictly lower thresholds, so a mass at a quantile is harmless. -/
lemma centreQuant_join (h : LineInput.{v}) (hk : X.KernelInput)
    (hq : X.Quantiles a) (hδ : δ ∈ Ioo (0:ℝ) 1) (u : ℝ) (hw : |w| ≤ a+1)
    (hp : 0 ≤ p) (hq' : 0 ≤ q) :
    X.centreQuant u p w δ + X.centreQuant u q w δ ≤ X.centreQuant u (p+q) w (δ^2) := by
  suffices hx : X.topQuant p w δ + X.topQuant q w δ ≤ X.topQuant (p+q) w (δ^2) by
    unfold centreQuant
    linarith only [hx]
  by_contra! hs
  let e := (X.topQuant p w δ + X.topQuant q w δ - X.topQuant (p+q) w (δ^2))/2
  have he : 0 < e := half_pos (sub_pos.mpr hs)
  have h₁ := X.topQuant_strict hq hw hδ hp (sub_lt_self _ he)
  have h₂ := X.topQuant_strict hq hw hδ hq' (sub_lt_self _ he)
  have h₃ := (mul_lt_mul_of_pos_right h₁ hδ.1).trans
    (mul_lt_mul_of_pos_left h₂ (hδ.1.trans h₁))
  have hj := h₃.trans_le (score_join_prob h hk hp hq' w _ _)
  rw [← sq, show X.topQuant p w δ - e + (X.topQuant q w δ - e) =
    X.topQuant (p+q) w (δ^2) by unfold e; ring] at hj
  exact hj.not_ge (X.topQuant_upper hq hw (quantile_square hδ) (add_nonneg hp hq'))

lemma centreQuant_reflect (X : Diagram Ω) (h : LineInput.{v}) (r l δ : ℝ) :
    X.centreQuant 0 r (0+l) δ = X.centreQuant 0 r (0-l) δ := by
  rw [zero_add,zero_sub,centreQuant,centreQuant,topQuant,topQuant]
  have he (s : ℝ) : X.law.real {ω | s < X.score 0 r (-l) 0 ω} =
      X.law.real {ω | s < X.score 0 r l 0 ω} :=
    congrArg ENNReal.toReal ((X.score_reflect h r l).measure_mem_eq (measurableSet_Ioi (a := s)))
  simp_rw [he]

end Diagram

end TetrominoDeposition.Ages

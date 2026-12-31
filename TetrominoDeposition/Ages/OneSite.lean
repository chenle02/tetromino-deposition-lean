/-
Le Chen. Transfer a one-site estimate at either tilt to any deterministic slab. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.JoinQuantile
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u w H V δ p : ℝ}

def OneSite (X : Diagram Ω) (r w V B ε : ℝ) : Prop :=
  ∀ p ∈ Icc 0 r, ∀ a : ℝ, ∀ i : ℤ,
    X.law.real {ω | B < |X.score a p w i ω - p*V|} ≤ ε

lemma typical_translate (h : LineInput.{v})
    (hval : X.law.real {ω | 5*(H/δ) <
      |X.score 0 p w 0 ω - p * X.speed u - X.centreQuant u p w δ|} ≤ 3*δ)
    (hshift : |X.centreQuant u p w δ - (V-X.speed u)*p| ≤ 60*(H/δ))
    (b : ℝ) (i : ℤ) :
    X.law.real {ω | 65*(H/δ) < |X.score b p w i ω - p*V|} ≤ 3*δ := by
  have hm : MeasurableSet {z : ℝ | 65*(H/δ) < |z - p*V|} :=
    measurableSet_lt measurable_const (continuous_id'.sub continuous_const).abs.measurable
  have he : X.law.real {ω | 65*(H/δ) < |X.score b p w i ω - p*V|} =
      X.law.real {ω | 65*(H/δ) < |X.score 0 p w 0 ω - p*V|} :=
    congrArg ENNReal.toReal ((X.score_law h b p w i).measure_mem_eq hm)
  rw [he]
  refine (measureReal_mono ?_).trans hval
  intro ω hω
  by_contra hn
  have hh := abs_le.mp (le_of_not_gt (show ¬ 5*(H/δ) <
    |X.score 0 p w 0 ω - p * X.speed u - X.centreQuant u p w δ| from hn))
  change 65*(H/δ) < |X.score 0 p w 0 ω - p*V| at hω
  apply hω.not_ge
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,(abs_le.mp hshift).1,(abs_le.mp hshift).2]

end Diagram

end TetrominoDeposition.Ages

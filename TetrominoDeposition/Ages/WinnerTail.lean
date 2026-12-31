/-
Le Chen. Localization of all maximizing starts, including ties. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {c C u r l D ξ t : ℝ}

lemma winner_shortfall (h : LineInput.{v}) (ht : X.Tails c C u r l D ξ)
    (hr : 0 ≤ r) (ht' : 1 ≤ t) (y : ℤ) :
    X.law.real {ω | t*D < r*X.speed u - X.score 0 r u y ω} ≤ C*Real.exp (-c*t) := by
  have hm : MeasurableSet {s : ℝ | t*D < r*X.speed u - s} :=
    measurableSet_lt measurable_const (measurable_const.sub measurable_id)
  have he : X.law.real {ω | t*D < r*X.speed u - X.score 0 r u y ω} =
      X.law.real {ω | t*D < r*X.speed u - X.score 0 r u 0 ω} :=
    congrArg ENNReal.toReal ((X.score_law h 0 r u y).measure_mem_eq hm)
  rw [he]
  simpa only [sub_self] using (ht r le_rfl t ht').2 r ⟨hr,le_rfl⟩

/-- Uniform over ties at a prescribed terminal site. -/
lemma winner_tail (h : LineInput.{v}) (ht : X.Tails c C u r l D ξ)
    (hl : 0 < l) (hr : 0 ≤ r) (hD : 0 < D) (ht' : 1 ≤ t) (y : ℤ) :
    X.law.real {ω | ∃ z : ℤ, X.HasScore 0 r u z y ω (X.score 0 r u y ω) ∧
      (4*t)*(D/l) < |(z:ℝ)-y-ξ*r|} ≤ 2*C*Real.exp (-c*t) := by
  have hs := winner_shortfall h ht hr ht' y
  have hp := (ht r le_rfl t ht').1 y y le_rfl
    (by rw [sub_self]; exact (div_pos hD hl).le)
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hs hp).trans_eq (by ring)))
  rintro ω ⟨z,hz,hz'⟩
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have hn' : r*X.speed u - X.score 0 r u y ω ≤ t*D := not_lt.mp hn
  refine ⟨r,⟨hr,le_rfl⟩,y,⟨le_rfl,le_rfl⟩,z,X.score 0 r u y ω,?_,?_⟩
  · rw [sub_self]
    exact hz
  · rw [← mul_div_assoc] at hz'
    linarith only [hn',(div_lt_iff₀ hl).mp hz']

end TetrominoDeposition.Ages.Diagram
